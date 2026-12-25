module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryNarrow

@[expose] public section

/-! # Charge a conditional continuation against a single saved coset -/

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
variable {w : α → Route} {s : ∀ i, Source (w i)} {A D : ∀ i, Set (s i).G}

theorem Answer.bind (h : Answer Γ s A) (k : Shown Γ s)
    (sub : ∀ i, D i ⊆ A i)
    (run : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ c : ∀ i, GeneratorCoset (s (e i)).G,
        (∀ i, answers (some (c i)) = A (e i)) →
        Scan.Table Δ (fun i => (s (e i)).old (c i).rep) →
        Shown Δ (fun i => (s (e i)).tail (c i)) →
        Answer Δ (fun i => (s (e i)).tail (c i))
          (fun i => (s (e i)).back (c i) ⁻¹' D (e i))) :
    Answer Γ s D := by
  obtain ⟨r,z,q⟩ := h
  let Ω := Γ.adjoin (fun i => Solvable.reply (s i).old (r i))
  suffices H : Answer Ω s D by
    obtain ⟨a,v,u⟩ := H
    exact ⟨a,z.letWord v,u⟩
  have rd : Word Ω (fun i => Solvable.reply (s i).old (r i)) := Word.input Ω none
  apply Answer.split (P := fun i => r i = none)
    (Solvable.absent (fun i => (s i).old) r rd)
  · refine ⟨fun _ => none,Word.bit _ false,fun i => ?_⟩
    have t := sub i.val
    rw [← q,i.property] at t
    exact Set.eq_empty_of_subset_empty t |>.symm
  let β := {i // r i ≠ none}
  let e := @Subtype.val α (fun i => r i ≠ none)
  let Δ := Ω.reindex e
  have j : Inclusion Γ Δ e := ⟨some,fun _ _ => rfl⟩
  choose c hc using fun i : β => Option.ne_none_iff_exists'.mp i.property
  have v : Word Δ (fun i => Solvable.reply (s (e i)).old (some (c i))) :=
    (rd.reindex e).congr (fun i => congrArg (Solvable.reply _) (hc i))
  have a := k.pull j
  obtain ⟨l,t⟩ := Solvable.parts (fun i => (s (e i)).old) (fun i => some (c i)) a.m v
  have full (i : β) : answers (some (c i)) = A (e i) :=
    (congrArg answers (hc i).symm).trans (q _)
  exact Answer.shift a c t (fun i => (sub (e i)).trans (full i).ge)
    (run j c full t (a.tail c l))
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
