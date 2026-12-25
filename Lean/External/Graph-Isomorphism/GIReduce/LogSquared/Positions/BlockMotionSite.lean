module

public import GIReduce.LogSquared.Positions.BlockMotionComparison

@[expose] public section

/-!
# Every scheduled key gives an exact site on the full preimage
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

namespace ArrayChart
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module (ZMod p) Z]
    {U : Sections.Cover A (ZMod p) G Z} {P : Presentation p U.twist N}
    (R : ArrayChart U P) (X Y : Submodule A Z)
    [∀ i j, DecidableEq (Iso P.D i j)]
    (s : List (G ⧸ N)) (l : List (Fin P.n)) (τ : G ⧸ N → G)
    (hτ : Function.RightInverse τ (QuotientGroup.mk' N))
local notation "B₀" => ArrayData.profile (ZMod p) (data R X Y)

include hτ in
def site (q : Key P.D s B₀ l) :
    Site P.D s B₀ l (QuotientGroup.mk' N) τ U.spaces (R.parts X) (R.parts Y) q := by
  obtain ⟨⟨i,j,t⟩,hq⟩ := q
  obtain ⟨_,_,hr,hm⟩ := (calls_iff P.D s B₀ l i j t).mp hq
  have ht := rep_hits P.D i j s t hm
  have h : P.D.W.act j (QuotientGroup.mk' N (τ t)⁻¹) = i := by
    rw [map_inv,hτ]
    exact (P.D.W.act_eq_iff i j t).mp ht
  have he : R.rank i X = R.rank j Y := ((run_iff B₀ i j).mp hr).1.2.2.2
  have hf := (R.rank_move h Y).symm.trans he.symm
  exact ⟨R.comparison X (U.move Y (τ t)⁻¹) i hf,R.encode i,R.encode_inj i,
    R.encoded_move X _ i hf,R.encoded_target X Y i h hf⟩

end ArrayChart

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

