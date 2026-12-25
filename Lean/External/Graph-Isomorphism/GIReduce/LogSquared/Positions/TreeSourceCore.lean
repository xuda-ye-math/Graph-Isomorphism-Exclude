module

public import GIReduce.LogSquared.Positions.TreeSeparateCommon
public import GITheory.LogSquared.Positions.MoveGapPull
public import GIReduce.LogSquared.Positions.FrameSearch

@[expose] public section

/-!
# The low-movement join fixes the source of the common candidate
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

open Discrepancy
variable {S : Type} [Group S] (f : S →* HeavyProduct D) (hi : Function.Injective f)

attribute [local instance] productEq
variable [Fintype ι] [DecidableEq S] (s : List S) (hs : listGroup s = ⊤)
    (J : Finset (Heavy A w u))
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {C : Type} [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F] (x y : V)

open Batch
variable (r₁ t k : ℕ)

variable [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)

variable (c : GeneratorCoset S) (he : c.solutions =
  commonTest D f hi s hs J R b x y r₁ t Test.familyCap field a)

open GI.FiniteAlgebra.Transport

def sourceNames :=
  (productNamed D).onGroup (f.comp (listGroup c.generators).subtype)

include he in
theorem core_fixes (main : CFSG)
    (hj : ∀ g ∈ listGroup c.generators, ∀ i ∉ J, f g i = 1) :
    (sourceNames D f c).core t ≤
      (R.action.subspaces.stabilizer (rowSpan F (cyclicRows a x))).comap
        (listGroup c.generators).subtype := by
  refine iSup_le fun Y => iSup_le fun hY => ?_
  let L := listGroup c.generators
  have _ := hY.1
  have _ : Group.IsPerfect (Y.map L.subtype) := Group.IsPerfect.map _
  have hp : Y.map L.subtype ≤ L := by
    rintro _ ⟨v,_,rfl⟩
    exact v.property
  have hm : (productNamed D).movement ((Y.map L.subtype).map f) ≤ 4*t := by
    rw [Subgroup.map_map]
    simp only [Named.movement,Movement.along]
    exact hY.2
  intro g hg
  have hv := separate_common D f hi s hs J R b x y r₁ t field a c he
    (Y.map L.subtype) hp hm main (fun z hz => hj z (hp hz)) g.val
    (Subgroup.mem_map_of_mem _ hg)
  rw [mixedSet_eq R.action a R.commutes] at hv
  exact hv

end Chart

end Mixed
end GI.LogSquared.Positions
end

