namespace random_stuff ------------------------------

def x : Int :=
  3

#check Type 1

#eval (1 - x)

def add (n : Nat) (m : Nat) : Nat :=
  n + m
  -- if n < m then m else n

#eval add 14 5

def add14 :=
  add 14

#eval add14 5

#check (add)

def joinStringsWith (sep s1 s2 : String) : String :=
  String.append s1 (String.append sep s2)

#eval joinStringsWith ", " "Hello" "World"

#check joinStringsWith

def volume (a b c : Nat) : Nat :=
  a * b * c
#eval volume 2 3 4

variable (p q r : Prop)

theorem trival (h : p ∧ q) : p :=
  And.left h

theorem trival_verbose (h : p ∧ q) : p :=
  (fun (innerh : p ∧ q) => And.left innerh) h

theorem o2i (hnpq : ¬p ∨ q) : p → q :=
  (fun (hp : p) => Or.elim hnpq (fun hnp : ¬p => absurd hp hnp) (fun hq : q => hq))

theorem i2o (hqp : p → q) : ¬p ∨ q :=
  Classical.byCases (fun hp : p => Or.intro_right (¬p) (hqp hp))
    (fun hnp : ¬p => Or.intro_left q hnp)

theorem impiffnor : (p → q) ↔ (¬p ∨ q) :=
  Iff.intro (i2o p q) (o2i p q)

example (hnp : ¬p) (hq : q) (hqp : q → p) : r :=
  absurd (hqp hq) hnp

end random_stuff ------------------------------

--------------------------------------------------
namespace sec_3_1 ------------------------------

#check And

#check Or

#check Not

#print Not -- YES!

#check Prop

end sec_3_1 ------------------------------

--------------------------------------------------
namespace sec_3_2 ------------------------------

set_option linter.unusedVariables false
variable {p : Prop}
variable {q : Prop}

theorem t1 (hp : p) (hq : q) : p :=
  hp

axiom hp : p

theorem t2 : q → p :=
  t1 hp

end sec_3_2 ------------------------------

--------------------------------------------------
namespace sec_3_3 ------------------------------

--------------------------------------------------
namespace sec_3_3_1 ------------------------------

variable (p q : Prop)

example (hp : p) (hq : q) : p ∧ q :=
  And.intro hp hq

#check fun (hp : p) (hq : q) => And.intro hp hq

variable (p q : Prop)

example (h : p ∧ q) : p :=
  And.left h

example (h : p ∧ q) : q :=
  And.right h

variable (p q : Prop)

---- IDEA: explain with real types ----
example (h : p ∧ q) : q ∧ p :=
  And.intro (And.right h) (And.left h)

end sec_3_3_1 ------------------------------

--------------------------------------------------
namespace sec_3_3_3 ------------------------------

variable (p q : Prop)

example (hpq : p → q) (hnq : ¬q) : ¬p := fun hp : p => show False from hnq (hpq hp)

theorem t1 (hp : p) (_hq : q) : p :=
  hp

#print t1

variable (p q r : Prop)

example (hnp : ¬p) (hq : q) (hqp : q → p) : r :=
  absurd (hqp hq) hnp

end sec_3_3_3 ------------------------------

end sec_3_3 ------------------------------

--------------------------------------------------
namespace sec_3_7 ------------------------------
end sec_3_7 ------------------------------

namespace sec_4 ------------------------------

namespace sec_4_3 ------------------------------

variable (a b c d e : Nat)

theorem T (h1 : a = b) (h2 : b = c + 1) (h3 : c = d) (h4 : e = 1 + d) : a = e :=
  calc
    a = b := h1
    _ = c + 1 := h2
    _ = d + 1 := congrArg Nat.succ h3
    _ = 1 + d := Nat.add_comm d 1
    _ = e := Eq.symm h4

/- theorem T2
 - (h1 : a = b)
 - (h2 : b = c + 1)
 - (h3 : c = d)
 - (h4 : e = 1 + d)
 - : a = e
 -   :=
 - Eq.trans
 -   h1
 -   (Eq.trans
 -     h2
 -     (congrArg Nat.succ h3)) -/

open Classical

variable (α : Type) (p q : α → Prop)
variable (r : Prop)

example : (∃ x : α, r) → r := (fun ⟨a, r⟩ => r)
example (a : α) : r → (∃ x : α, r) := (fun hr => ⟨a, hr⟩)
example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r :=
  Iff.intro
    (fun ⟨w, hp, hr⟩ => ⟨⟨w, hp⟩, hr⟩)
    (fun ⟨⟨w, hp⟩, hr⟩ => ⟨w, hp, hr⟩)
example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) :=
  Iff.intro
    (fun ⟨w, h⟩ => Or.elim h
      (fun hp => Or.inl ⟨w, hp⟩)
      (fun hq => Or.inr ⟨w, hq⟩))
    (fun h => Or.elim h
      (fun ⟨w, hp⟩ => ⟨w, Or.inl hp⟩)
      (fun ⟨w, hq⟩ => ⟨w, Or.inr hq⟩))

example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) := Iff.intro
  (fun hpx : (∀ x, p x) =>
    (fun hnpx : ∃ x, ¬ p x => Exists.elim hnpx
      (fun a => (fun hnp : ¬p a => hnp (hpx a)))))
  (fun hne : ¬∃ x, ¬p x => show ∀ x, p x from
    (fun a : α =>
      show p a from byContradiction
        (fun npa : ¬ p a=> absurd ⟨a, npa⟩ hne)))

example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) := Iff.intro
  (fun he : (∃ x, p x) => show ¬ (∀ x, ¬ p x) from
    (fun han : (∀ x, ¬ p x) => show False from
    Exists.elim he (fun a => fun hp : p a => absurd hp (han a))))
  (fun hnan : ¬ (∀ x, ¬ p x) => show (∃ x, p x) from
    byContradiction
      (fun hne : ¬ ∃ x, p x =>
        have han : ∀ x, ¬ p x :=
        (fun x =>
          (fun hp : p x =>
          have hep : ∃ x, p x := ⟨x, hp⟩
          show False from hne hep))
      show False from hnan han))

example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) := Iff.intro
  (fun h : ¬ ∃ x, p x => show ∀ x, ¬ p x from
    (fun a => (fun hp => h ⟨a, hp⟩)))
  (fun h : ∀ x, ¬ p x => show ¬ ∃ x, p x from
    (fun hep : ∃ x, p x  =>
      Exists.elim hep fun a =>
        have hnp : ¬ p a := h a
        fun hp : p a => hnp hp))

example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) := Iff.intro
  (fun h : ¬ ∀ x, p x => show ∃ x, ¬ p x from
  -- sorry)
   byContradiction
   fun hne : ¬ ∃ x, ¬ p x => sorry
   -- fun hep : ∃ x, ¬ p x => Exists.elim hep sorry
   )
  --------
  -- hne sorry)
  --------
  --   have hap : ∀ x, p x :=
  --   (fun a => )
  -- ⟨sorry, sorry⟩)
  --   have h1 : ∀ x, p x := (fun x => sorry)
  (fun h : ∃ x, ¬ p x => show ¬ ∀ x, p x from sorry)

example : (∀ x, p x → r) ↔ (∃ x, p x) → r := sorry
example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r := sorry
example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) := sorry

end sec_4_3 ------------------------------

end sec_4 ------------------------------

namespace sec_5 ------------------------------

namespace sec_5_1 ------------------------------

theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
    --sorry
    ---
    -- apply And.intro
    -- exact hp
    -- apply And.intro
    -- exact hq
    -- exact hp
    ---
    -- apply And.intro hp ; apply And.intro hq hp
    ---
    apply And.intro
    . exact hp
    . apply And.intro
      . exact hq
      . exact hp

#print test

example (p q r : Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  apply Iff.intro
  . intro h
    apply Or.elim (And.right h)
    . intro hq
      apply Or.inl
      apply And.intro
      . exact And.left h
      . exact hq
    . intro hr
      apply Or.inr
      apply And.intro
      . exact And.left h
      . exact hr
  . intro h
    apply Or.elim h
    . intro hpq
      apply And.intro
      . exact And.left hpq
      . apply Or.inl
        exact And.right hpq
    . intro hpr
      apply And.intro
      . exact And.left hpr
      . apply Or.inr
        exact And.right hpr
end sec_5_1 ------------------------------

end sec_5 ------------------------------
