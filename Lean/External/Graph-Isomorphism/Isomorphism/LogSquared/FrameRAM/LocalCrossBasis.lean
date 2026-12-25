module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossLists

@[expose] public section

/-! # A gate generating list in the inherited permutation numbering -/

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

abbrev action := c.v.act.comp c.group.subtype
abbrev generators (d : c.Split) : List c.group := fullList c.group d.basis d.equal
theorem top (d : c.Split) : listGroup (c.generators d) = ⊤ :=
  fullList_eq _ _ _

theorem inherited (d : c.Split) :
    (c.generators d).map c.action = d.basis.map c.v.act :=
  (List.map_map (f := c.group.subtype) (g := c.v.act)).symm.trans
    (congrArg (List.map c.v.act) (liftList_map _ _ d.equal.le))

variable {z : α → Cross}
structure Listed (Γ : Formula.Context α) {z : α → Cross} (d : ∀ i, (z i).Split) : Prop
    extends Visible Γ z where
  basis : PermList Γ (fun i => ((z i).generators (d i)).map (z i).action)
  reps : PermList Γ (fun i => (d i).reps.map (z i).v.act)

theorem Visible.listed (h : Visible Γ z) : ∃ d, Listed Γ (z := z) d := by
  obtain ⟨d,m,n⟩ := h.split
  exact ⟨d,h,Word.congr m (fun i => congrArg (Codec.permutation _).list.put
    ((z i).inherited (d i)).symm),n⟩

variable {d : ∀ i, (z i).Split}
theorem Listed.pull (h : Listed Γ d) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (k : Inclusion Γ Δ e) : Listed Δ (z := z ∘ e) (fun i => d (e i)) :=
  ⟨h.toVisible.pull k,Word.weaken h.basis k,Word.weaken h.reps k⟩
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
