module

public import GIReduce.Bound.LogSquared.Factors.Tower

@[expose] public section

/-!
# The normal image comparisons and outer union preserve the fee convention
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)
variable {hg} (hp : hg.NoSurcharge)
include hp

variable {E : ℕ} {a : Fin m} (P : Plan μ ρ σ a B E) (c : Cells G n) (f : Reply I)

theorem inner_fee (y : Cells (σ.stabilizer a) n) :
    (inner R hg rels hr P y).localCost f = 0 := by
  unfold inner solveChain refineRows
  apply climb_fee _ _ _ (hp.pull _)

theorem trial_fee (j : Fin m) : (trial R hg rels hr P c j).localCost f = 0 := by
  unfold trial
  split
  · rename_i v _
    rw [branch,Query.localCost_bind,Query.localCost_bind,Query.localCost,
      inner_fee R rels hr hp,matrix_fee _ _ (slice_fee R rels hr hp ρ σ a c v.rep f)]
  · rfl

theorem solve_fee : (solve R hg rels hr P c).localCost f = 0 := by
  rw [solve,Query.localCost_bind,Query.localCost,Collect.localCost]
  simp [trial_fee R rels hr hp]

end GI.LogSquared.Star
