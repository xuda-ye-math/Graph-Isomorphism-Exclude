module

public import GIReduce.LogSquared.Positions.TreeDualChartLocal

@[expose] public section

/-!
# Embed the heavy product into a named family without adding passive permutations
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.Service GI.Position.WreathAction
open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

open Passive Passive.DualAxis
variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

def heavyFamily : RootFamily p r where
  I := Heavy A w u
  T := component D
  points i := Fintype.ofList (D.chart (A.color i.val)).elements.rows
    (D.chart (A.color i.val)).elements.all
  L := heavyLocal D
  fields i := inferInstanceAs (Finite (D.chart (A.color i.val)).F)
  prime i := D.heavy _ i.property
  faithful := heavyLocal_faithful D
  count := chart_count h
  width i := (heavyLocal_bits D i).le.trans (h.bounded i.val)

theorem heavy_widthSum : (heavyFamily D h).widthSum ≤ LinearLayout.mass A w :=
  product_mass D

def heavyEmbedding : HeavyProduct D →* Full (heavyFamily D h).T Unit :=
  (MonoidHom.id (HeavyProduct D)).prod 1

theorem heavyEmbedding_injective : Function.Injective (heavyEmbedding D h) :=
  fun _ _ he => congrArg Prod.fst he

theorem heavyEmbedding_solvable :
    Group.IsSolvable (perm (heavyEmbedding D h)).toPerm.range :=
  Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq

def heavySeeds [Fintype ι] : Seeds (HeavyProduct D) := by
  let _ : DecidableEq D.Base := inferInstanceAs (DecidableEq (∀ i, (D.chart i).G))
  let _ := product_finite D
  let U := Chart.productDomain D
  let l := productGenerators D
  refine ⟨U.reduce l,(U.reduce_eq l).trans (product_top D),?_⟩
  exact (compressWith_order U.member_iff l).trans (Subgroup.card_le_card_group _)

end Chart

end Mixed
end GI.LogSquared.Positions
end

