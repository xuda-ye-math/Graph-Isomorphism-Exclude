module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimary

@[expose] public section

/-! # Restrict both readings without changing either order of points -/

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
open GI.RAM.Auxiliary.SingleExponential.BasisRAM
variable {w : Route}

abbrev root (x : Request) : Source x.w := ⟨x.j.H,x.j.incl,x.j.injective,x.j.seeds⟩

theorem input {x : α → Request} (k : Route.Read Γ (fun i => (x i).w))
    (d : Data Γ (fun i => (x i).before)) :
    Shown Γ (fun i => root (x i)) := by
  refine ⟨k.degree,k.order.degree,d.seeds,?_⟩
  have l := k.image (fun i => (x i).j.seeds.entries.map (x i).j.incl) (by
    apply Word.congr d.seeds
    intro i
    simp only [List.map_map]
    rfl)
  apply Word.congr l
  intro i
  simp only [List.map_map]
  rfl

namespace Source
variable (s : Source w)
abbrev act (K : Subgroup s.G) := s.old.comp K.subtype
def sectionOf (K : Subgroup s.G) (t : Seeds K) : Source w where
  G := K
  incl := s.incl.comp K.subtype
  inj := s.inj.comp K.subtype_injective
  seeds := t

def label : s.G →* Full w.panel.T (Fin w.degree) :=
  (1 : s.G →* (∀ i, w.panel.T i)).prod s.old
theorem label_inj : Function.Injective s.label := by
  intro g h e
  exact s.faithful (congrArg Prod.snd e)
def route : Stacks.Route s.G where
  Y := Fin w.degree
  z := w.limits
  panel := w.panel
  incl := s.label
  injective := s.label_inj
  degree := w.degree
  act := s.old
  faithful := s.faithful
  seeds := s.seeds
end Source

variable {w : α → Route} {s : ∀ i, Source (w i)}
theorem Shown.restrict (h : Shown Γ s)
    (K : ∀ i, Subgroup (s i).G) (t : ∀ i, Seeds (K i))
    (ht : PermList Γ (fun i => (t i).entries.map ((s i).act (K i)))) :
    Shown Γ (fun i => (s i).sectionOf (K i) (t i)) := by
  refine ⟨h.m,h.n,ht,?_⟩
  have l := h.read (fun i => (t i).entries.map (K i).subtype) (by
    apply Word.congr ht
    intro i
    simp only [List.map_map]
    rfl)
  apply Word.congr l
  intro i
  simp only [List.map_map]
  rfl

def Answer (Γ : Formula.Context α) {w : α → Route} (s : ∀ i, Source (w i))
    (A : ∀ i, Set (s i).G) : Prop :=
  ∃ r : ∀ i, Option (GeneratorCoset (s i).G),
    Word Γ (fun i => Solvable.reply (s i).old (r i)) ∧ ∀ i, answers (r i) = A i

theorem Answer.change {A B : ∀ i, Set (s i).G} (h : Answer Γ s A)
    (e : ∀ i, A i = B i) : Answer Γ s B := by
  obtain ⟨r,t,q⟩ := h
  exact ⟨r,t,fun i => (q i).trans (e i)⟩
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
