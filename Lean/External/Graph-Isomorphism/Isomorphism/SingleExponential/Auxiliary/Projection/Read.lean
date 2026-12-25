module

public import Isomorphism.SingleExponential.Auxiliary.Projection.Cases

@[expose] public section

/-!
# Projection reports available to callers

A proper branch receives its displayed target and replacement
coefficient basis. The common branch receives both final records
and the target unit in the ambient matrix coordinates.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.ProjectionRAM

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Projected
open Formula First First.Image GI.RAM.Quartic BasisRAM

structure Stable {α : Type} (Γ : Formula.Context α) (q : α → Board)
    (t : ∀ i, (q i).Stable) : Prop where
  live : Live Γ q (fun i => (t i).toState)
  value : Word Γ (fun i => (q i).op (t i).value.val.val)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {q : α → Board}

namespace Stable

variable {t : ∀ i, (q i).Stable} (h : Stable Γ q t)
include h

theorem reindex (f : β → α) :
    Stable (Γ.reindex f) (fun j => q (f j)) (fun j => t (f j)) :=
  ⟨h.live.reindex f,h.value.reindex f⟩

end Stable

namespace Visible

variable (h : Visible Γ q)
include h

theorem by_project {w : α → Bits}
    (empty : ∀ {β : Type} (f : β → α) (t : ∀ j, (q (f j)).Empty),
      (∀ j, (q (f j)).project = Outcome.empty (t j)) →
      Word (Γ.reindex f) (fun j => w (f j)))
    (left : ∀ {β : Type} (f : β → α) (t : ∀ j, (q (f j)).Left),
      (∀ j, (q (f j)).project = Outcome.left (t j)) →
      Word (Γ.reindex f) (fun j => (q (f j)).vec (t j).target) →
      Correction (Γ.reindex f) (fun j => (q (f j)).b) (fun j => (t j).basis.2) →
      Word (Γ.reindex f) (fun j => w (f j)))
    (right : ∀ {β : Type} (f : β → α) (t : ∀ j, (q (f j)).Right),
      (∀ j, (q (f j)).project = Outcome.right (t j)) →
      Word (Γ.reindex f) (fun j => (q (f j)).vec (t j).target) →
      Correction (Γ.reindex f) (fun j => (q (f j)).b) (fun j => (t j).basis.2) →
      Word (Γ.reindex f) (fun j => w (f j)))
    (common : ∀ {β : Type} (f : β → α) (t : ∀ j, (q (f j)).Stable),
      (∀ j, (q (f j)).project = Outcome.common (t j)) →
      Stable (Γ.reindex f) (fun j => q (f j)) t →
      Word (Γ.reindex f) (fun j => w (f j))) : Word Γ w := by
  have a := h.project.drop (Num.const _ 2)
  apply by_report (fun i => (q i).project) h.project empty
  · intro β f t ht
    have hu : Word (Γ.reindex f) (fun j => (q (f j)).question (t j).target (t j).basis) :=
      (a.reindex f).congr fun j => by rw [Function.comp_apply,ht]; rfl
    obtain ⟨y,c⟩ := read_question (h.reindex f) hu
    exact left f t ht y c
  · intro β f t ht
    have hu : Word (Γ.reindex f) (fun j => (q (f j)).question (t j).target (t j).basis) :=
      (a.reindex f).congr fun j => by rw [Function.comp_apply,ht]; rfl
    obtain ⟨y,c⟩ := read_question (h.reindex f) hu
    exact right f t ht y c
  · intro β f t ht
    have hu : Word (Γ.reindex f) (fun j => Double.join ((q (f j)).snapshot (t j).toState)
        ((q (f j)).op (t j).value.val.val)) :=
      (a.reindex f).congr fun j => by rw [Function.comp_apply,ht]; rfl
    obtain ⟨s,v⟩ := Double.read_join hu
    exact common f t ht ⟨⟨h.reindex f,s⟩,v⟩

end Visible

end GI.RAM.Auxiliary.SingleExponential.ProjectionRAM
