module

public import GIReduce.LogSquared.Positions.TreeDualPickLayer
public import Isomorphism.LogSquared.FrameRAM.LocalCrossKernels
public import GIReduce.LogSquared.Positions.TreeDualPickBudget

@[expose] public section

/-! # The effective diagonal has the same central defect as the abstract one -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service GI.LogSquared.Wide.Wire
open FrameTree FrameTree.Levels
namespace Cross
variable (c : Cross)

def byTable {A X : Type} [Group X] {S : A → Type} [∀ i, Group (S i)]
    (u : ∀ i, X →* S i) (m : Collapse A ↥(leaders u))
    (he : ∀ a, (m.send a).val = (u a).ker) : Pick u where
  index := ⟨m.rep,m.inj⟩
  eq j := (he (m.rep j)).symm.trans (congrArg Subtype.val (m.right j))

abbrev takeFirst := byTable c.axis c.classes (fun _ => rfl)
abbrev simple := c.takeFirst.factor c.site c.projection
abbrev block := c.takeFirst.piece c.site c.projection c.account
abbrev quotient := c.takeFirst.projection c.site c.projection c.pass
abbrev drop := strippedRead c.site c.projection c.pass c.actual c.stripped
abbrev δ := QuotientGroup.mk' c.drop.ker

theorem imagesOnto : ∀ i, Function.Surjective (c.projection i) := c.b.imageOnto

theorem onto : Function.Surjective (c.takeFirst.projection c.site c.projection c.pass) :=
  @Pick.full _ _ _ _ _ _ _ _ _ _ _ _ _ c.site c.projection c.pass c.takeFirst
    _ (fun i => (c.slot i).indices) (fun i => (c.slot i).simple)
    (fun i => (c.slot i).perfect) c.leaderType c.imagesOnto (data_small c.data.passive)

theorem kernel : (c.takeFirst.projection c.site c.projection c.pass).ker =
    (jointRead c.site c.projection c.pass).ker :=
  c.takeFirst.exact_kernel c.site c.projection c.pass

theorem layer : ImageLayer (c.takeFirst.projection c.site c.projection c.pass)
    (QuotientGroup.mk' (strippedRead c.site c.projection c.pass c.actual c.stripped).ker)
    c.v.p (centralMass c.site c.projection c.pass c.actual c.stripped) :=
  (Outcome.layer c.site c.projection c.pass c.account c.actual c.stripped c.A
    c.outcome).of_kernel c.kernel
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
