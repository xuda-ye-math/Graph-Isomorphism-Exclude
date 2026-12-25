module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimarySource
public import Isomorphism.LogSquared.FrameRAM.TransversalBasis
public import Isomorphism.LogSquared.FrameRAM.SharedShift

@[expose] public section

/-! # Read a successful coset as a fresh primary instance -/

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
open Blocks.Sections GI.FiniteAlgebra.Dispatch
namespace Source
variable {w : Route} (s : Source w) (c : GeneratorCoset s.G)

def tail := letI := s.finite; s.sectionOf (Tail.group c) (Bands.Data.tailSeeds c)
abbrev back (g : (s.tail c).G) := (g : Tail.group c).val*c.rep

theorem cover {A : Set s.G} (h : A ⊆ answers (some c)) :
    s.back c '' (s.back c ⁻¹' A) = A := by
  apply Set.image_preimage_eq_of_subset
  intro g hg
  exact ⟨(⟨g*c.rep⁻¹,h hg⟩ : Tail.group c),inv_mul_cancel_right _ _⟩

end Source

variable {w : α → Route} {s : ∀ i, Source (w i)}
theorem Shown.tail (h : Shown Γ s) (c : ∀ i, GeneratorCoset (s i).G)
    (hc : PermList Γ (fun i => (c i).generators.map (s i).old)) :
    Shown Γ (fun i => (s i).tail (c i)) := by
  let _ := fun i => (s i).finite
  exact h.restrict (fun i => Tail.group (c i)) (fun i => Bands.Data.tailSeeds (c i))
    (Transversal.generators (fun i => (s i).old) (fun i => (s i).faithful)
      c h.m hc (fun _ => groupMember) (fun _ => groupMember_spec))

namespace Answer
variable {A D : ∀ i, Set (s i).G}

theorem split {P : α → Prop} [DecidablePred P] (hp : Num Γ (fun i => bit (P i)))
    (yes : Answer (Γ.reindex (@Subtype.val α P)) (w := w ∘ Subtype.val)
      (fun i => s i.val) (fun i => A i.val))
    (no : Answer (Γ.reindex (@Subtype.val α (fun i => ¬P i))) (w := w ∘ Subtype.val)
      (fun i => s i.val) (fun i => A i.val)) : Answer Γ s A := by
  obtain ⟨y,hy,ey⟩ := yes
  obtain ⟨n,hn,en⟩ := no
  let r : ∀ i, Option (GeneratorCoset (s i).G) := fun i => if e : P i then y ⟨i,e⟩ else n ⟨i,e⟩
  refine ⟨r,cases_word hp ?_ ?_,?_⟩
  · exact hy.congr fun i => by simp only [r,dite_eq_left i.property]; rfl
  · exact hn.congr fun i => by simp only [r,dite_eq_right i.property]; rfl
  intro i
  dsimp only [r]
  split
  · exact ey _
  · exact en _

theorem shift (h : Shown Γ s) (c : ∀ i, GeneratorCoset (s i).G)
    (hr : Scan.Table Γ (fun i => (s i).old (c i).rep))
    (sub : ∀ i, A i ⊆ answers (some (c i)))
    (t : Answer Γ (fun i => (s i).tail (c i))
      (fun i => (s i).back (c i) ⁻¹' A i)) : Answer Γ s A := by
  obtain ⟨r,v,q⟩ := t
  refine ⟨_,sharedShift (fun i => (s i).old) (fun i => (Tail.group (c i)).subtype)
    (fun i => (c i).rep) r h.m hr v,fun i => ?_⟩
  erw [Result.shift_exact,q]
  exact (s i).cover (c i) (sub i)
end Answer
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
