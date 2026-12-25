module

public import GIE.Layers.Write

@[expose] public section

/-! # A split intersection gives a certificate by duplicating one nontrivial action -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Records (Weighted)
open GI.LogSquared GI.LogSquared.QuotientChief
variable {e : α → Gap}

structure Detector (q : Gap) where
  u : ℕ
  a : q.R →* Perm (Fin u)
  lower : q.B ≤ a.ker
  upper : ∃ g ∈ q.U, a g ≠ 1

namespace Detector

variable {q : Gap} (v : Detector q) (t : q.split)

def duplicate := q.retract v.a t v.lower

theorem coincide : ∀ g ∈ q.P, v.a g = v.duplicate t g :=
  fun _ h => (q.retract_left v.a t v.lower h).symm

theorem differ : ∃ g, v.a g ≠ v.duplicate t g := by
  obtain ⟨g,u,h⟩ := v.upper
  exact ⟨g,by rw [duplicate,q.retract_right _ _ _ u]; exact h⟩

def mark := q.diagonal v.a (v.duplicate t) (v.coincide t) (v.differ t)

theorem build {v : ∀ i, Detector (e i)} (h : Given Γ e) (w : Num Γ (fun i => (v i).u))
    (a : Images (e := e) Γ (fun i => (v i).a)) (s : ∀ i, (e i).split) :
    Shown Γ (fun i => ((v i).mark (s i)).mark) :=
  diagonal_word (e := e) (a := fun i => (v i).a) (d := fun i => (v i).duplicate (s i))
    w a (h.retract (a := fun i => (v i).a) w a s (fun i => (v i).lower))
    (fun i => (v i).coincide (s i)) (fun i => (v i).differ (s i))

end Detector

end GIE.Descent.Gap
