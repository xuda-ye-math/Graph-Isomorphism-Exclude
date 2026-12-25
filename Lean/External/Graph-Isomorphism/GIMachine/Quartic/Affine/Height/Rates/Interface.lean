module

public import GIMachine.Quartic.Affine.Height.Interface
public import GIMachine.Quartic.Binary.Basic

@[expose] public section

/-!
# Components of the deterministic alternating recognition test

The trials are a bounded list of group elements on the given domain.
The profile test accepts one candidate by a short orbit certificate.
Both routines operate even when the group has no alternating model.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Service GI.Height.Compute

abbrev Orders : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → Atom.View) (s : ∀ a, List (v a).G),
    Num Γ (fun a => (v a).n) → Shown Γ v s →
    Word Γ (fun a => GI.RAM.Quartic.Binary.code ((v a).D.order (s a)))

abbrev Trials : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → Atom.View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤) {k : α → ℕ},
    Num Γ (fun a => (v a).n) → Shown Γ v s → Num Γ k →
    Shown Γ v (fun a => (Detect.trials (v a).D (s a) (hs a) (k a)).data)

abbrev Profiles : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → Atom.View) (s : ∀ a, List (v a).G)
    {k : α → ℕ} (g : ∀ a, (v a).G),
    Num Γ (fun a => (v a).n) → Shown Γ v s → Num Γ k →
    Scan.Table Γ (fun a => (v a).act (g a)) →
    Num Γ (fun a => bit (Detect.test (s a) (k a) (g a) = true))

end GI.RAM.First.Quartic.Inflation.Affine.Height
