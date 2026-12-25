module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyEndpoint

@[expose] public section

/-! # Keep both permutation readings throughout primary descent -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.RAM.Auxiliary.SingleExponential GI.Service
namespace Primary
structure Source (w : Route) where
  G : Type
  [group : Group G]
  incl : G →* w.B
  inj : Function.Injective incl
  seeds : Seeds G

attribute [instance] Source.group
variable {w : Route}
namespace Source
variable (s : Source w)
abbrev old := w.act.comp s.incl
abbrev f := w.forth.comp s.incl
abbrev next := w.regular.comp s.f
theorem faithful : Function.Injective s.old := w.faithful.comp s.inj
abbrev finite : Finite s.G := Finite.of_injective _ s.faithful
abbrev rows := Lifts.kernelList s.old w.regular s.f s.seeds.entries

theorem exact_rows : listGroup s.rows = s.f.ker := by
  rw [rows,Lifts.kernelList_spec s.old w.regular s.faithful w.regular_inj s.f,
    s.seeds.top,top_inf_eq]

theorem primary (h : IsPGroup w.p w.forth.ker) : IsPGroup w.p s.f.ker := by
  apply (h.comap_of_injective s.incl s.inj).to_le
  intro g hg
  exact hg

end Source

structure Shown (Γ : Formula.Context α) {w : α → Route} (s : ∀ i, Source (w i)) : Prop where
  m : Num Γ (fun i => (w i).degree)
  n : Num Γ (fun i => (w i).order.degree)
  src : PermList Γ (fun i => (s i).seeds.entries.map (s i).old)
  dst : PermList Γ (fun i => (s i).seeds.entries.map (s i).next)
namespace Shown
variable {w : α → Route} {s : ∀ i, Source (w i)} (h : Shown Γ s)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Shown Δ (w := w ∘ e) (fun i => s (e i)) :=
  ⟨h.m.weaken inc,h.n.weaken inc,h.src.weaken inc,h.dst.weaken inc⟩

theorem kernel : PermList Γ (fun i => (s i).rows.map (s i).old) :=
  Pullback.kernelList (fun i => (s i).old) (fun i => (w i).regular)
    (fun i => (s i).faithful) (fun i => (w i).regular_inj) (fun i => (s i).f)
    (fun i => (s i).seeds.entries) h.m h.n h.src h.dst

theorem read (l : ∀ i, List (s i).G)
    (hl : PermList Γ (fun i => (l i).map (s i).old)) :
    PermList Γ (fun i => (l i).map (s i).next) :=
  Atom.Lift.transfer (fun i => (s i).old) (fun i => (s i).next)
    (fun i => (s i).faithful) (fun i => (s i).seeds.entries) l
    (fun i => (s i).seeds.top) h.m h.n h.src h.dst hl
end Shown
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
