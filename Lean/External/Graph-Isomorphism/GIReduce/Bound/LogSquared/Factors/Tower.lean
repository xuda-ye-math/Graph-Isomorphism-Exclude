module

public import GIReduce.Bound.LogSquared.Factors.Tariff

@[expose] public section

/-!
# Passing the fee convention through slices and refinement towers
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)
variable {hg} (hp : hg.NoSurcharge)
include hp

theorem slice_fee (ρ : RightAction G (Fin n)) (σ : RightAction G (Fin m)) (a : Fin m)
    (c : Cells G n) (u : G) (f : Reply I) (i j : Fin n) :
    (slice R hg rels hr ρ σ a c u i j).localCost f = 0 := by
  rw [slice,Query.localCost_bind,Query.localCost,Nat.add_zero]
  exact hp.common _ _ _ _ _ _ _

theorem pair_fee (p : Layer ρ σ) (h : Limits B V p) (a : Fin m)
    (hf : μ.ker ≤ ρ.toPerm.ker) (c : Cells G n) (b : Fin m) (f : Reply I) :
    (pair R hg rels hr p h a hf c b).localCost f = 0 := by
  unfold pair
  split
  · rfl
  exact hp.star _ _ _ _ _ _ _ _ _ _ _ _ _

theorem climb_fee (T : Tower B V ρ) (hf : μ.ker ≤ ρ.toPerm.ker) (c : Cells G n) (f : Reply I) :
    (climb R hg rels hr T hf c).localCost f = 0 := by
  induction T with
  | root => rfl
  | step p h _ up ih =>
    rw [climb,Query.localCost_bind,ih,Nat.add_zero]
    apply matrix_fee
    exact fun a b => pair_fee R rels hr hp p h a hf c b f

end GI.LogSquared.Star
