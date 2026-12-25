module

public import Isomorphism.LogSquared.FrameRAM.LocalGroupAction
public import Isomorphism.LogSquared.FrameRAM.SubtableRead

@[expose] public section

/-! # Testing the projected subgroup by its displayed generators -/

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
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}

structure Member (Γ : Formula.Context α) {a : α → Space} (S : ∀ i, Subgroup (a i).G) : Prop where
  test : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, (a (e i)).G, Label Δ g → Num Δ (fun i => bit (g i ∈ S (e i)))

theorem Member.pull (h : Member Γ S) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Member Δ (a := a ∘ e) (fun i => S (e i)) := by
  constructor
  intro γ Ξ t w
  exact h.test (e := e ∘ t) ⟨w.port ∘ inc.port,fun j i =>
    (w.value (inc.port j) i).trans (inc.value j (t i))⟩

theorem Member.generated (d : Read Γ a) (l : ∀ i, List (a i).G)
    (hl : PermList Γ (fun i => (l i).map (a i).display.act))
    (he : ∀ i, listGroup (l i) = S i) : Member Γ S := by
  constructor
  intro β Δ e inc g hg
  have dp := d.pull inc
  have q : PermList Δ (fun i => (l (e i)).map (a (e i)).display.act) := Word.weaken hl inc
  apply (q.member (dp.regularTable hg) dp.order).congr
  intro i
  change bit ((a (e i)).display.act (g i) ∈ listGroup ((l (e i)).map (a (e i)).display.act)) = _
  erw [listGroup_map (a (e i)).display.act (l (e i)),Subgroup.mem_map_iff_mem (a (e i)).display.faithful,he]
  rfl

theorem Member.rows (w : Member Γ S) (d : Read Γ a) :
    Subtable.Read Γ (fun i => ⇑(S i).subtype) (fun i => (a i).labels)
      (fun i => (S i).subtype_injective) := by
  apply Subtable.read _ _ d.order
  let n := fun i => (a i).order
  apply (w.test (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
      (fun z => (a z.1).labels.rows.get z.2) (numbered _)).congr
  intro z
  apply congrArg bit
  exact propext ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨y,ey⟩; rw [← ey]; exact y.property⟩
end Local

end Node

end GI.LogSquared.FrameRAM
end
