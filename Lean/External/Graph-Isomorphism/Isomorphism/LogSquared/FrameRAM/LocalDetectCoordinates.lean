module

public import Isomorphism.LogSquared.FrameRAM.LocalDetectAccepted
public import GIReduce.LogSquared.Positions.TreeDualDetectSpan

@[expose] public section

/-! # Recovering the high subgroup and its coordinate list from a matrix table -/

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
open DualAxis.Detect
variable {p r : α → ℕ} {k : ∀ i, High (a i).G (p i) (r i)}

def Space.positions (q : Space) {p r : ℕ} (h : High q.G p r) :
    Collapse (Accepted (sectionBits r) q.G) h.I :=
  ⟨q.accepted (sectionBits r),(Detect.axes h).index,(Detect.axes h).onto⟩

namespace Paired
variable (d : Paired Γ f) (hr : Num Γ r) (k : ∀ i, High (a i).G (p i) (r i))
include d hr

theorem high : Member Γ (a := a) (fun i => (k i).E) := by
  apply Member.generated d.toRead _ (d.acceptedGens (section_num hr))
  intro i
  apply (Detect.axes (k i)).span_list
  intro x
  simp only [Space.generators,List.mem_map]
  exact ⟨by rintro ⟨y,_,rfl⟩; exact y.property,fun h => ⟨⟨x,h⟩,CoverTable.all _ _,rfl⟩⟩

theorem positions : Collapse.Visible Γ (fun i => (a i).positions (k i)) := by
  have hb := section_num hr
  refine ⟨(d.accepted hb).count,?_⟩
  intro β Δ e inc x y hx hy
  have m := d.pull inc
  have z := m.accepted (hb.weaken inc)
  have u := m.twice (g := fun i => (x i).val) (z.rank x hx)
  have w := m.twice (g := fun i => (y i).val) (z.rank y hy)
  apply (u.eq m.toRead w).congr
  exact fun i => congrArg bit (propext ((Detect.axes (k (e i))).same (x i) (y i)).symm)
end Paired
end Local

end Node

end GI.LogSquared.FrameRAM
end
