-- def <FN> (<ARG> : <TYPE>) : <RETTYPE> := <EXPR(ARG)>
def double_fn (n : Nat) : Nat := 2 * n
def twenty := double_fn 10 -- NO PARENTHESIS!!!
#eval twenty

def double_alt : Nat → Nat := fun (n : Nat) => 2 * n
def twohundred := double_alt 100
#eval twohundred

#eval (fun n => 3 * n) 10 -- this gives 3 * 10 i.e. 30

def add       (n m : Nat) : Nat := n + m
def curry_add (n m : Nat) : Nat := n + m
#eval curry_add 3 4 -- this is 7
#check (curry_add) -- hence the Nat → (Nat → Nat) type

#check 42 -- Nat is default
#check (double_fn)
#check (add) -- Type: Nat → Nat → Nat
#check (add 3)
#check Nat → Nat

-- COMPUTING WITH PROPOSITIONS --

variable (p q : Prop)
theorem pq_impl_p (hpq : p ∧ q) : p := hpq.left
#check pq_impl_p

-- start with OR show ->
theorem o2i (hnpq : ¬p ∨ q) : p → q
-- the input is the hypothesis of the OR
-- i.e. hnpq "of type ¬p ∨ q"
-- the result something of type p -> q
:=
  (fun -- implication = function
  (hp : p) -- implication from p
  =>
  Or.elim hnpq -- deconstruct the input OR hypothesis
  (fun hnp : ¬p => absurd hp hnp) -- if the left side is true, it's a contradiction
  (fun hq : q => hq)) -- if the right side is true, then it must be true

theorem i2o (hqp : p → q) : ¬p ∨ q :=
  Classical.byCases -- of p
  -- if p, we we apply p -> q and get q (as the right of OR)
  (fun hp : p => Or.intro_right (¬p) (hqp hp))
  -- if not p, then we can just use not p (as the left of OR)
  (fun hnp : ¬p => Or.intro_left q hnp)

theorem impiffnor : (p → q) ↔ (¬p ∨ q) :=
  Iff.intro (i2o p q) (o2i p q)

-- DEPENDENT TYPES ARE RELATIONS --

def divides (m n : Nat) : Prop := m ∣ n
#check (divides)   -- Nat → Nat → Prop: a binary relation
#check divides 2   -- Nat → Prop: a predicate ("is even"), curried!
#check divides 2 4 -- Prop, true: it has a proof
#check divides 2 5 -- Prop, false: it has no proof

-- COMPUTING WITH QUANTIFIERS --

-- pq_impl_p from before, but now "for every x"
theorem all_pq_impl_p
    (α : Type) (P Q : α → Prop)
    (h : ∀ x : α, P x ∧ Q x)
    : ∀ x : α, P x :=
  fun x => -- "let x be arbitrary" = take x as a function argument
    (h x).left -- h applied to x is a proof of P x ∧ Q x
#check all_pq_impl_p

theorem all_self_eq : ∀ n : Nat, n = n :=
  fun _ => rfl -- rfl proves n = n by reflexivity
#check all_self_eq    -- ∀ (n : Nat), n = n
#check all_self_eq 42 -- 42 = 42, i.e. ∀-elimination is just application

theorem div2_div3_impl_div6 : ∀ n : Nat, 2 ∣ n ∧ 3 ∣ n → 6 ∣ n :=
  -- n ∈ ℕ from the formula became the type of n,
  -- the rest is the → function as before
  fun n hdiv23 => by omega -- ∣ needs arithmetic, the omega tactic does it

theorem ex_self_eq : ∃ n : Nat, n = n :=
  ⟨42, rfl⟩ -- the anonymous constructor ⟨witness, proof⟩
#check ex_self_eq

theorem ex_even : ∃ n : Nat, 2 ∣ n :=
  Exists.intro 4 ⟨2, rfl⟩ -- ⟨42, rfl⟩ is short for this
  -- (2 ∣ 4 is itself an ∃: ⟨2, rfl⟩ says 4 = 2 * 2)
#check ex_even

-- all_pq_impl_p from before, but now with ∃
theorem ex_pq_impl_ex_p
    (α : Type) (P Q : α → Prop)
    (h : ∃ x : α, P x ∧ Q x)
    : ∃ x : α, P x :=
  Exists.elim h -- deconstruct h, like Or.elim before
    (fun x hpq => -- we get SOME x and a proof of P x ∧ Q x
      ⟨x, hpq.left⟩) -- reuse the same x as the witness
#check ex_pq_impl_ex_p
