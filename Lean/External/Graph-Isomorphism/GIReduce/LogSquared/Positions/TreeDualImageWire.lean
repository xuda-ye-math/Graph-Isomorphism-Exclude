module

public import GIReduce.LogSquared.Positions.TreeDualImageCodes

@[expose] public section

/-!
# Convert an arbitrary field packet to a canonical one at its original price
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service Function
variable {G H X : Type} [Group G] [Group H] (f : G →* H)
    (p : ℕ) [Fact p.Prime]
    [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X)

def codePackets : Packets p f (codeReply f p) (codeCost f p) := by
  classical
  intro F _ _ _ q
  let n := finrank (ZMod p) F - 1
  let E := GaloisField p (n+1)
  let e : E ≃ₐ[ZMod p] F := (fieldCode p F).symm
  letI : Algebra E F := e.toRingEquiv.toRingHom.toAlgebra
  have he : Bijective (algebraMap E F) := e.bijective
  let V := Fin q.n → F
  let T := Cut.coverOf (relabel he q.ρ)
  have sc : ∀ g ∈ (f.comp q.H.subtype).ker, ∃ a : Eˣ, ∀ z, T.act g z = (a : E) • z := by
    intro g hg
    obtain ⟨c,hc⟩ := q.scalar g hg
    obtain ⟨a,ha⟩ := relabel_unit (V := V) he c
    exact ⟨a,fun v => (hc v).trans (ha v)⟩
  have : FiniteDimensional E V := Module.Finite.of_finite
  let z := Cut.sendSpaces D q.H.subtype q.H.subtype_injective q.seeds T
    (Module.finBasis E V) sc (sendCode f p n)
    (q.x.range.restrictScalars E) (q.y.range.restrictScalars E)
  refine Cut.widen (Cut.rename z ?_) ?_
  · rw [Cut.hit_eq]
    exact relabel_set he q.ρ q.x.range q.y.range
  · have h := finrank_mul_finrank E F V
    rw [finrank_of_bijective_algebraMap he,one_mul] at h
    rw [← packet_charge,Cut.charge,Cut.charge,relabel_rank he,← h,
      e.toLinearEquiv.finrank_eq]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

