module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Frame

@[expose] public section

/-!
# Evaluating a numbered element of a solvable frame

These closure properties permit changing the generator list while
retaining the original coordinate probes. A proof operates uniformly
on all semantic families and all register contexts.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula

structure Evaluates : Prop where
  images : ∀ {α : Type} {Γ : Context α} {F : α → Frame}, Data Γ F →
    ∀ g : ∀ a, (F a).N.G, Scan.Table Γ (fun a => (F a).act (g a)) →
      Word Γ (fun a => (F a).rows ((F a).images (g a)))
  apply : ∀ {α : Type} {Γ : Context α} {F : α → Frame}, Data Γ F →
    ∀ g : ∀ a, (F a).N.G, Scan.Table Γ (fun a => (F a).act (g a)) →
      ∀ v : ∀ a, (F a).N.V, Word Γ (fun a => (F a).row (v a)) →
        Word Γ (fun a => (F a).row ((F a).N.action.act (g a) (v a)))
  displacement : ∀ {α : Type} {Γ : Context α} {X : α → Job}, Input Γ X →
    ∀ g : ∀ a, (X a).N.G, Scan.Table Γ (fun a => (X a).act (g a)) →
      Word Γ (fun a => (X a).row ((X a).x.f (g a)))

end GI.RAM.First.Quartic.Inflation.Solvable
