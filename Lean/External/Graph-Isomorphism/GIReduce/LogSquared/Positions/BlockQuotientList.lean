module

public import GIReduce.LogSquared.Positions.BlockRowProgram

@[expose] public section

/-!
# Listing the quotient and finding a preimage from the bounded transversal
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module Discrepancy FrameTree.Levels Coupling GI.LogSquared.Coordinates
namespace Scan
variable {G : Type} [Group G] (N : Subgroup G) [N.Normal] (check : G → Bool)
    (ok : ∀ g, check g = true ↔ g ∈ N) (s : List G) (cap : ℕ)

abbrev values := (tails N check ok s cap).map (QuotientGroup.mk' N)

theorem equivalent (g h : G) :
    QuotientGroup.mk' N g = QuotientGroup.mk' N h ↔ g*h⁻¹ ∈ N := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
  rfl

theorem distinct : (values N check ok s cap).Nodup := by
  have h := RightCosets.distinct N check ok s cap
  unfold RightCosets.Distinct List.Nodup at h
  rw [List.pairwise_map] at h
  rw [values, List.Nodup, List.pairwise_map]
  apply h.imp
  intro g v hv he
  exact hv ((cosets_iff N g v).mpr ((equivalent N g v).mp he))

def representative (q : G ⧸ N) :=
  letI := cosetEq N check ok
  ((tails N check ok s cap).find? fun g => decide (QuotientGroup.mk' N g = q)).getD 1

variable [Finite G] (hs : listGroup s = ⊤) (hc : N.index ≤ cap)

include hs hc in
theorem all (q : G ⧸ N) : q ∈ values N check ok s cap := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N q
  obtain ⟨r,hr,he⟩ := (RightCosets.output N check ok s cap hs hc).covers g
  exact List.mem_map.mpr ⟨r,hr,((equivalent N g r).mpr he).symm⟩

include hs hc in
theorem section_ok : Function.RightInverse (representative N check ok s cap)
    (QuotientGroup.mk' N) := by
  intro q
  obtain ⟨v,hv,he⟩ := List.mem_map.mp (all N check ok s cap hs hc q)
  let _ := cosetEq N check ok
  unfold representative
  cases hh : (tails N check ok s cap).find? (fun g => decide (QuotientGroup.mk' N g = q)) with
  | none => exact False.elim ((List.find?_eq_none.mp hh) _ hv (decide_eq_true he))
  | some u =>
    have hu := List.find?_some hh
    exact of_decide_eq_true hu

end Scan

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

