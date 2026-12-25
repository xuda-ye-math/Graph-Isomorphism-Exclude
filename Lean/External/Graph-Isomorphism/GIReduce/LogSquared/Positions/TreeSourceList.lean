module

public import GIReduce.LogSquared.Positions.TreeSourceCore

@[expose] public section

/-!
# Generate the low-movement join inside the successful candidate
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
variable [Fintype ι] [DecidableEq S] (c : GeneratorCoset S)

abbrev sourceVectors (i : Heavy A w u) : Fintype ((sourceNames D f c).V i) :=
  heavyVectors D (assignment D) (assignment_fixed D) i

abbrev sourceEq (i : Heavy A w u) : DecidableEq ((sourceNames D f c).V i) :=
  vectorEq D (assignment D) (assignment_fixed D) i

abbrev sourceForms (i : Heavy A w u) : Fintype ((sourceNames D f c).covectors i) :=
  forms D (assignment D) (assignment_fixed D) i

abbrev sourceFormEq (i : Heavy A w u) : DecidableEq ((sourceNames D f c).covectors i) :=
  formEq D (assignment D) (assignment_fixed D) i

attribute [local instance] sourceVectors sourceEq sourceForms sourceFormEq

variable (t : ℕ)

def sourceList := (sourceNames D f c).coreList
  ((labelDomain D f hi).restrict (listGroup c.generators))
  (Service.fullList _ c.generators rfl) (Service.fullList_eq _ _ rfl)
  (sourceNames D f c).catalogue t

theorem sourceList_eq :
    listGroup (sourceList D f hi c t) = (sourceNames D f c).core t :=
  Named.coreList_eq _ _ _ _ _ _

theorem sourceList_length :
    (sourceList D f hi c t).length ≤ Fintype.card D.lifted.Point ^ 2 :=
  Named.core_size _ _ _ _ _ _

end Chart

end Mixed
end GI.LogSquared.Positions
end

