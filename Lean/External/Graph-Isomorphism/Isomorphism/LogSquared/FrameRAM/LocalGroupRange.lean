module

public import Isomorphism.LogSquared.FrameRAM.LocalGroupMotion
public import Isomorphism.LogSquared.FrameRAM.LocalCollapseTable

@[expose] public section

/-! # Computing the group of distinct linear actions by comparing vector rows -/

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

def Space.squash (b : Space) : Collapse b.G b.act.range :=
  ⟨b.labels,b.act.rangeRestrict,b.act.rangeRestrict_surjective⟩

def Space.actual (b : Space) : Space where
  G := b.act.range
  F := b.F
  V := b.V
  act := b.act.range.subtype
  labels := b.squash.after
  vectors := b.vectors

theorem Read.sameAction (d : Read Γ a) (hg : Label Γ g) (hh : Label Γ h) :
    Num Γ (fun i => bit ((a i).act (g i) = (a i).act (h i))) := by
  let n := fun i => (a i).degree
  let v := fun z : Σ i, Fin (n i) => (a z.1).vectors.rows.get z.2
  have hv := numbered (Γ := Γ) (fun i => (a i).vectors)
  have l := d.lift n
  apply (every (fun i => (a i).vectors) d.degree
    (fun i x => (a i).act (g i) x = (a i).act (h i) x)
    (Read.equal (l.move (g := fun z => g z.1) (x := v) (hg.liftFin n) hv)
      (l.move (g := fun z => h z.1) (x := v) (hh.liftFin n) hv))).congr
  exact fun _ => congrArg bit (propext ⟨LinearEquiv.ext,fun e x => DFunLike.congr_fun e x⟩)

theorem Read.squash (d : Read Γ a) :
    Collapse.Visible Γ (fun i => (a i).squash) := by
  refine ⟨d.order,?_⟩
  intro β Δ e inc g h hg hh
  apply ((d.pull inc).sameAction (g := g) (h := h) hg hh).congr
  intro i
  apply congrArg bit
  apply propext
  constructor
  · intro s
    apply (a (e i)).act.range.subtype_injective
    exact s
  · intro s
    exact congrArg (a (e i)).act.range.subtype s
end Local

end Node

end GI.LogSquared.FrameRAM
end
