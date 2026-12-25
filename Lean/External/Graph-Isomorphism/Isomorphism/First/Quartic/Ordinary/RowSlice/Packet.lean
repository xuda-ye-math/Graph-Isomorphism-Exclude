module

public import Isomorphism.First.Quartic.Ordinary.RowSlice.Panels
public import Isomorphism.First.Quartic.Ordinary.RowPull.Projection

@[expose] public section

/-!
# Reading a compressed packet for either side test

The second homogeneous block gives the common subgroup. Its copy in
each ambient side acts by the same permutation, so the projection
column needed by both return decoders is simply the diagonal copy.
The two representatives are read separately and need not be equal.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus
open GI.Height GI.Height.Alignment
open GI.RAM.ShortRead

namespace Case

variable {r : Tables.Rates} (x : Case r)

abbrev Packet := x.A.Packet x.B x.u
abbrev Ready := x.A.Ready x.B x.u
abbrev packet (p : x.Packet) := QuarticJoined.present x.target p.value
abbrev host (p : x.Packet) := x.row.panel.common p.C
abbrev π (p : x.Packet) := x.A.commonMap x.B p.value x.u p.inside

abbrev first : Half r := ⟨x,x.A,x.s.left_aligned x.w⟩
abbrev second : Half r := ⟨x,x.B,x.s.right_aligned x.w⟩

abbrev left (p : x.Packet) := x.toSetup.solve
  (x.R.firstTrial x.ord x.main x.estimates (x.s.contains x.w) x.A x.B (x.s.left_aligned x.w) p)

abbrev right (p : x.Packet) := x.toSetup.solve
  (x.R.secondTrial x.ord x.main x.estimates (x.s.contains x.w) x.A x.B (x.s.right_aligned x.w) p)

end Case

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {x : α → Case r}
    (h : Rows.Measured Γ (fun i => (x i).row))
    (z : ∀ i, (x i).Packet)
    (hz : Word Γ (fun i => (x i).packet (z i)))
include h

theorem width : Num Γ (fun i => (x i).size) := h.top.degree.add (h.count heightOperations)

include hz

theorem packetData :
    PermList Γ (fun i => (z i).value.generators.map (x i).target.action) ∧
    Scan.Table Γ (fun i => (x i).target.action (z i).value.rep) :=
  Pullback.parts (fun i => (x i).target.action) (fun i => (z i).value)
    ((width (x := x) h).add (width (x := x) h)) hz

theorem common : Rows.Panel.Known Γ (fun i => (x i).host (z i)) :=
  (h.panel heightOperations).normalized (fun i => (x i).A) (fun i => (x i).B)
    (fun i => (z i).value) (packetData (x := x) h z hz).1

theorem targetColumn :
    Column Γ (fun i => (z i).C.host)
      (fun i => (x i).target.action.comp ((x i).π (z i))) := by
  have hc := common (x := x) h z hz
  let u := fun i => (z i).C.host.action
  exact ⟨hc.degree,hc.degree.add hc.degree,hc.cover,
    pairList u u (fun i => (z i).C.source) hc.degree hc.degree hc.cover hc.cover⟩

theorem representatives :
    Scan.Table Γ (fun i => (x i).A.presented.permutation (z i).value.rep.1) ∧
    Scan.Table Γ (fun i => (x i).B.presented.permutation (z i).value.rep.2) := by
  let u := fun i => (x i).A.presented.permutation.comp
    (MonoidHom.fst (x i).A.projection.hull (x i).B.projection.hull)
  let v := fun i => (x i).B.presented.permutation.comp
    (MonoidHom.snd (x i).A.projection.hull (x i).B.projection.hull)
  let l := fun i => (z i).value
  have hs := width (x := x) h
  obtain ⟨a,b⟩ := Rows.Paired.split u v l hs hz
  exact ⟨(Pullback.parts u l hs a).2,(Pullback.parts v l hs b).2⟩

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

