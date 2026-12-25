module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutGroup
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimary

@[expose] public section

/-! # Compute image-kernel generators after every subgroup restriction -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed

open GI.Vector.Homogeneous.Split.Atoms GI.LogSquared.CoreRAM
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Session
variable (s : Session)

abbrev rows := Lifts.kernelList s.old s.q.play s.f s.seeds.entries

theorem exact_rows : listGroup s.rows = s.f.ker := by
  rw [rows,Lifts.kernelList_spec s.old s.q.play s.faithful s.q.faithful s.f,
    s.seeds.top,top_inf_eq]

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}

namespace Read
variable (h : Read Γ s)
include h
theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Read Δ (s ∘ e) := by
  obtain ⟨L,y,b⟩ := h.size
  exact ⟨h.joint.pull inc,Word.weaken h.seeds inc,L ∘ e,y.weaken inc,fun i => b (e i)⟩

theorem degree : Num Γ (fun i => (s i).a.degree) := h.joint.total
theorem image : PermList Γ (fun i => (s i).seeds.entries.map (s i).image) :=
  Node.Summand.Assembly.transform (X := fun i => (s i).G)
    (n := fun i => (s i).a.degree) (m := fun i => (s i).q.degree)
    (fun i => (s i).seeds.entries) (fun i => (s i).old) (fun i => (s i).image)
    h.degree h.seeds (fun k x hx => (h.joint.lift k).later (fun z => (s z.1).incl (x z)) hx)

theorem kernel : PermList Γ (fun i => (s i).rows.map (s i).old) :=
  Pullback.kernelList (fun i => (s i).old) (fun i => (s i).q.play)
    (fun i => (s i).faithful) (fun i => (s i).q.faithful) (fun i => (s i).f)
    (fun i => (s i).seeds.entries) h.degree h.joint.terms h.seeds h.image

theorem restrict (H : ∀ i, Subgroup (s i).G) (l : ∀ i, Seeds (H i))
    (hl : PermList Γ (fun i => (l i).entries.map ((s i).old.comp (H i).subtype))) :
    Read Γ (fun i => (s i).restrict (H i) (l i)) := ⟨h.joint,hl,h.size⟩

end Read
end Session
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
