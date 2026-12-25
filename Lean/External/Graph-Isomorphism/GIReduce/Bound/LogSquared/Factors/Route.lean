module

public import GIReduce.Bound.LogSquared.Factors.Outer

@[expose] public section

/-!
# No nested surcharge in a complete route through permuted factors
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)
variable {hg} (hp : hg.NoSurcharge)
include hp

variable {E W : ℕ} (p : Layer ρ σ) (a : Fin m) (hf : μ.ker ≤ ρ.toPerm.ker)
    (c : Cells G n) (f : Reply I) (S : Site (p.children a).action B E W)

theorem arrow_fee (b : Fin m) : (arrow R hg rels hr p a hf c S b).localCost f = 0 := by
  unfold arrow
  split
  · rfl
  rw [enter,Query.localCost_bind,Query.localCost_bind,Query.localCost]
  unfold childSolve factor
  rw [solve_fee _ _ _ (hp.pull _),Nat.add_zero,childCells]
  apply matrix_fee
  exact fun _ _ => slice_fee R rels hr hp _ _ _ _ _ _ _ _

theorem follow_fee {X : Type} {D : Fin n → Set X} {h : ℕ}
    (P : Route μ X B E W V ρ D h) : (follow R hg rels hr P c).localCost f = 0 := by
  induction P with
  | root => rfl
  | step q p r cov hf S limit up ih =>
    rw [follow,Query.localCost_bind,ih,Nat.add_zero,fan,Query.localCost_bind,Query.localCost,
      Nat.add_zero,arrows]
    apply matrix_fee
    exact fun _ _ => arrow_fee R rels hr hp _ _ _ _ _ _ _

end GI.LogSquared.Star
