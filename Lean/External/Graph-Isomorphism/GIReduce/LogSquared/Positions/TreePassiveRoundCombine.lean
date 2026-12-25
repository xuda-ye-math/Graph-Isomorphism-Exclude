module

public import GIReduce.LogSquared.Positions.TreePassiveRoundFactors

@[expose] public section

/-!
# The active map hits the full quotient and centralizes the radical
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

def Paired.joint : (∀ i, (D i).position) →* ∀ i, T i :=
  MonoidHom.pi fun i => (D i).simple.comp (Pi.evalMonoidHom _ i)

theorem Axial.read : A.π.comp (A.combine D) = Paired.joint D := by
  refine MonoidHom.pi_ext fun i x => ?_
  rw [MonoidHom.comp_apply,Axial.combine,MonoidHom.noncommPiCoprod_mulSingle]
  change A.π (A.put i ((D i).first x)) = _
  rw [A.single]
  funext j
  change (Pi.mulSingle i ((D i).simple x) : ∀ j, T j) j = (D j).simple ((Pi.mulSingle i x : ∀ j, (D j).position) j)
  by_cases h : j = i
  · subst j; rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne h,Pi.mulSingle_eq_of_ne h,map_one]

theorem Axial.onto : Surjective (A.π.comp (A.combine D)) := by
  rw [A.read D]
  intro t
  choose g hg using fun i => (D i).simple_onto (t i)
  exact ⟨g,funext hg⟩

theorem Axial.commutes (x : ∀ i, (D i).position) (y : R) :
    Commute (A.combine D x) (A.radical y) := by
  have he : (A.combine D).range ≤ centralizer (A.π.ker : Set Q) := by
    rw [Axial.combine,MonoidHom.noncommPiCoprod_range]
    refine iSup_le fun i => ?_
    rintro _ ⟨w,rfl⟩
    exact mem_centralizer_iff.mpr fun z hz => (A.silent i ((D i).first w) z hz).symm
  have hy : A.radical y ∈ A.π.ker := A.image ▸ (show A.radical y ∈ A.radical.range from ⟨y,rfl⟩)
  exact (mem_centralizer_iff.mp (he ⟨x,rfl⟩) _ hy).symm

end Passive

end Mixed
end GI.LogSquared.Positions
end

