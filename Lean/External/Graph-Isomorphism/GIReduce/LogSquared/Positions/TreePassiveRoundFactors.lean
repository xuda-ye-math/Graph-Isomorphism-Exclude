module

public import GIReduce.LogSquared.Positions.TreePassiveRoundCommute

@[expose] public section

/-!
# Build the homomorphism on paired positions before adding the radical
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup
variable {I Q R : Type} [Fintype I] [DecidableEq I] {T : I → Type}
    [∀ i, Group (T i)] [Group Q] [Group R] {p : ℕ} {w : I → ℕ}
    (D : ∀ i, Paired (T i) p (w i))

/-- Q denotes the quotient by the normal characteristic-p kernel.
The axis images may share central elements. -/
structure Axial (Q R : Type) [Group Q] [Group R] where
  π : Q →* ∀ i, T i
  radical : R →* Q
  image : radical.range = π.ker
  put : ∀ i, (D i).H →* Q
  [perfect : ∀ i, Group.IsPerfect (D i).H]
  single : ∀ i x, π (put i x) = Pi.mulSingle i ((D i).q x)
  silent : ∀ i x, ∀ z ∈ π.ker, Commute (put i x) z

variable (A : Axial D Q R)

def Axial.link (i : I) := (A.put i).comp (D i).first

omit [Fintype I] in
theorem Axial.commute : Pairwise fun i j => ∀ x y,
    Commute (A.link D i x) (A.link D j y) := by
  intro i j hij x y
  let _ := A.perfect i
  apply lifts_commute A.π (A.put i) (A.silent i) (A.put j).range _
    ((D i).first x) _ ⟨(D j).first y,rfl⟩
  rintro a _ ⟨b,rfl⟩
  rw [A.single,A.single]
  apply funext
  intro k
  rw [Pi.mul_apply,Pi.mul_apply]
  by_cases hk : k = i
  · rw [Pi.mulSingle_eq_of_ne (hk ▸ hij : k ≠ j),one_mul,mul_one]
  rw [Pi.mulSingle_eq_of_ne hk,one_mul,mul_one]

def Axial.combine : (∀ i, (D i).position) →* Q :=
  MonoidHom.noncommPiCoprod (A.link D) (A.commute D)

end Passive

end Mixed
end GI.LogSquared.Positions
end

