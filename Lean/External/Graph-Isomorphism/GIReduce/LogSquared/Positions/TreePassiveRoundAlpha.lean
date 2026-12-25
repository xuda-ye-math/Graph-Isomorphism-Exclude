module

public import GIReduce.LogSquared.Positions.TreePassiveRoundCombine

@[expose] public section

/-!
# Combine all paired positions with the inherited radical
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
variable (A : Axial D Q R)

abbrev Paired.product (R : Type) := (∀ i, (D i).position) × R

def Axial.alpha : Paired.product D R →* Q :=
  MonoidHom.noncommCoprod (A.combine D) A.radical (A.commutes D)

theorem Axial.alpha_onto : Surjective (A.alpha D) := by
  intro y
  obtain ⟨g,hg⟩ := A.onto D (A.π y)
  have he : (A.combine D g)⁻¹ * y ∈ A.radical.range := by
    rw [A.image,MonoidHom.mem_ker,map_mul,map_inv,show A.π (A.combine D g) = _ from hg,
      inv_mul_cancel]
  obtain ⟨r,hr⟩ := he
  exact ⟨(g,r),by rw [alpha,MonoidHom.noncommCoprod_apply,hr,mul_inv_cancel_left]⟩

theorem Axial.read_alpha (g : Paired.product D R) :
    A.π (A.alpha D g) = Paired.joint D g.1 := by
  have hp : A.radical g.2 ∈ A.π.ker := by rw [← A.image]; exact ⟨_,rfl⟩
  rw [alpha,MonoidHom.noncommCoprod_apply,map_mul,MonoidHom.mem_ker.mp hp,mul_one,← A.read]
  rfl

theorem Axial.hidden (g : Paired.product D R) (hg : g ∈ (A.alpha D).ker) (i : I) :
    g.1 i ∈ center (D i).position := by
  apply (D i).central_simple
  have h := A.read_alpha D g
  rw [MonoidHom.mem_ker.mp hg,map_one] at h
  exact congrFun h.symm i

end Passive

end Mixed
end GI.LogSquared.Positions
end

