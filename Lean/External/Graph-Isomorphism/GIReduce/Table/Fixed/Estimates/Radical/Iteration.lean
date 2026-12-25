module

public import GIReduce.Table.Fixed.Estimates.Radical.State

@[expose] public section

/-!
# Computing the radical and a separating socle family

At each proper interval find a single atom. If its normal closure is
solvable we raise the base and restart. Otherwise we append the chief
factor and shrink the common centralizer by sifting. The number of
calls to the locator is at most the number of iterations. Termination
uses only a polynomial in the permutation degree.
-/

namespace GI.Tables.Fixed.Radical

variable {d k a : ℕ} {x : ImageTask d k}

structure Done (x : ImageTask d k) (a : ℕ) extends State x a where
  finished : current.group ≤ base.group

namespace State

variable (D : Joint.Locator d a 0) (s : State x a)

def advance (h : s.base.group < s.current.group) :
    {t : State x a // t.weight < s.weight} × ℕ :=
  let g := s.base.findAtom s.current h
  let U := s.base.grow g.elem
  letI := decidable_of_iff _ (s.base.perfect_iff U)
  if hp : Group.IsPerfect (ChiefStep.sectionGroup s.base.group U.group) then
    let e : Step s.base U := ⟨s.base.chief_grow _ g hp,hp⟩
    let y := Column.locate D e
    have hu : y.1.upper.group ≤ s.current.group := s.base.grow_le h.le g.inside
    (⟨s.add y.1 hu,s.add_lt y.1 hu⟩,y.2)
  else
    letI : Group.IsSolvable U.group := s.base.solvable_grow _ g hp
    (⟨reset U a,s.reset_lt U (s.base.strict_grow _ g)⟩,0)

def finish : (n : ℕ) → (s : State x a) → s.weight < n → Done x a × ℕ
  | 0,_,h => False.elim (Nat.not_lt_zero _ h)
  | n+1,t,h =>
    letI := t.current.leTest t.base
    if he : t.current.group ≤ t.base.group then (⟨t,he⟩,0)
    else
      let z := t.advance D (lt_of_le_not_ge t.above he)
      let w := finish n z.1.val (lt_of_lt_of_le z.1.property (Nat.le_of_lt_succ h))
      (w.1,z.2 + w.2)

theorem finish_price {L : ℕ}
    (hL : ∀ s : State x a, ∀ h, (s.advance D h).2 ≤ L)
    (n : ℕ) (h : s.weight < n) : (finish D n s h).2 ≤ n * L := by
  induction n generalizing s with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rw [finish]
    split
    · exact Nat.zero_le _
    · rw [Nat.succ_mul,add_comm (n * L)]
      exact Nat.add_le_add (hL _ _) (ih _ _)

end State

def compute (D : Joint.Locator d a 0) (x : ImageTask d k) : Done x a × ℕ :=
  State.finish D ((x.b ^ 2 + 1) ^ 2) (State.initial x a) (State.initial x a).length

end GI.Tables.Fixed.Radical
