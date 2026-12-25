module

public import GITheory.Auxiliary.SingleExponential.Central.Block
public import GITheory.Auxiliary.SingleExponential.Central.Transport

@[expose] public section

/-!
# Local matrices that respect both transition parities

The two blocks are used on every factor, regardless of the scalar sign
or the presence of odd transitions. Consequently the basis has a fixed
size and moving a factor uses only a permutation of its basis.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Matrix.GeneralLinearGroup Subgroup

variable {F G E : Type} [Field F] [Group G] [Group E]

variable {X : Type} [Fintype X] [LinearOrder X] {a b : X} {hab : a ≠ b}

abbrev Index (X : Type) := Clifford.Bits X × Bool

open scoped Classical in
def turning (u : MulAut (alternatingGroup X)) : Equiv.Perm (Index X) :=
  if u = 1 then 1 else Block.exchange _

@[simp] theorem turning_one : turning (1 : MulAut (alternatingGroup X)) = 1 := by
  simp [turning]

theorem turning_other {u : MulAut (alternatingGroup X)} (h : u ≠ 1) :
    turning u = Block.exchange _ := by simp [turning,h]

theorem turning_mul {u v : MulAut (alternatingGroup X)}
    (hu : u ∈ parity a b) (hv : v ∈ parity a b) :
    turning (u*v) = turning u * turning v := by
  by_cases h : u = 1
  · simp [h]
  by_cases k : v = 1
  · simp [k]
  rw [turning_other h,turning_other k,(Or.resolve_left hu h),(Or.resolve_left hv k),
    flip_square,turning_one,Block.exchange_square]

variable [DecidableEq F]

namespace Factor

variable {D : Extension F E G} {f f' : alternatingGroup X →* G}
    (B : Factor D f hab) (C : Factor D f' hab)

def doubled (i : Point a b) : GL (Index X) F := Block.pair (B.matrix i)

theorem doubled_cube (i : Point a b) : B.doubled i ^ 3 = 1 :=
  Block.cube (Clifford.lift_cube hab _ B.sign_square i)

theorem doubled_pair (i j : Point a b) (hne : i ≠ j) :
    (B.doubled i * B.doubled j)^2 = scalar (Index X) B.sign :=
  Block.square B.sign_square (Clifford.lift_pair hab _ B.sign_square _ _ hne)
    (Clifford.lift_pair hab _ B.sign_square _ _ hne.symm)

theorem doubled_eq (e : B.sign = C.sign) (i : Point a b) : B.doubled i = C.doubled i := by
  apply congrArg Block.pair
  apply Units.ext
  exact congrArg (fun c => Clifford.matrix c i) e

variable (hx : 9 ≤ Nat.card X) (g : E) (u : MulAut (alternatingGroup X))

def moves (x y : E) (A M : GL (Index X) F) :=
  MulAut.conj g x = y ∧ ∀ i j, M (turning u i) (turning u j) = A i j

include hx in
theorem transported (hu : u ∈ parity a b)
    (h : ∀ y, MulAut.conj (D.p g) (f y) = f' (u y)) (i : Point a b) :
    (u = 1 ∧ moves g u (B.x i) (C.x i) (B.doubled i) (C.doubled i)) ∨
    (u = flip a b ∧ moves g u (B.x i) (C.x i)⁻¹ (B.doubled i) (C.doubled i)⁻¹) := by
  by_cases e : u = 1
  · subst u
    have ht := B.same C hx g h
    refine .inl ⟨rfl,ht i,fun s t => ?_⟩
    rw [turning_one,B.doubled_eq C (B.same_sign C hx g (.inl ht))]
    rfl
  have hflip : u = flip a b := Or.resolve_left hu e
  have ht := B.reversed C hx g (by rw [hflip] at h; exact h)
  refine .inr ⟨hflip,ht i,fun s t => ?_⟩
  rw [turning_other e,B.doubled_eq C (B.same_sign C hx g (.inr ht))]
  exact Block.reverse _ _ _

end Factor

end GI.Auxiliary.SingleExponential.Central
