module

public import GIReduce.Bound.LogSquared.BuildChain.Run
public import GIReduce.Bound.LogSquared.Series.Affine

@[expose] public section

/-!
# Producing the primitive image chain from generators
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Series
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

open Factors.FirstLayer GI.Vector.Affine.Search

def image : BuildChain.Output (Node.bot ρ.toPerm.range n) (n^2) := by
  let q := ρ.toPerm.rangeRestrict
  have hg : listGroup (D.base.gens.map q) = ⊤ := by
    rw [listGroup_map,D.base.generated,Subgroup.map_top_of_surjective _
      ρ.toPerm.rangeRestrict_surjective]
  have y := BuildChain.build (points ρ) _ hg
  rw [Fintype.card_fin] at y
  exact y

variable (hp : ρ.Primitive) (main : GI.CFSG) (hn : n ≤ N)

include hp main hn in
theorem image_bound :
    let y := image D ρ
    y.rounds ≤ N^2 ∧ y.steps ≤ N^2 * (N^2+1) ∧ y.listed ≤ N^2 * N^massPower := by
  let y := image D ρ
  have he := y.depth.trans (Nat.pow_le_pow_left hn 2)
  have hu := hp.range.abelian_product (points ρ).faithful main.outer_order.degree
  rw [Nat.card_fin] at hu
  exact ⟨he,y.descent.trans (Nat.mul_le_mul he (Nat.succ_le_succ (Nat.pow_le_pow_left hn 2))),
    y.budget.trans (Nat.mul_le_mul he (hu.trans (Nat.pow_le_pow_left hn _)))⟩


end GI.LogSquared.Wide.Series
end
