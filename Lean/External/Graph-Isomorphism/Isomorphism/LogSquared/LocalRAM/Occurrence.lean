module

public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Selecting local transcripts on reached arguments

The extension outside the list carries no specification. Repeated
arguments keep their original multiplicities in the concatenation.
-/

set_option autoImplicit false
namespace GI.LogSquared.Feedback.Local
universe u v
variable {I : Type u} {J : Type v}

theorem pickScripts (qs : List I) (R : I → List J → Prop)
    (h : ∀ q ∈ qs, ∃ l, R q l) :
    ∃ s : I → List J, ∀ q ∈ qs, R q (s q) := by
  have h' : ∀ q, ∃ l, q ∈ qs → R q l := by
    intro q
    by_cases hq : q ∈ qs
    · obtain ⟨l, hl⟩ := h q hq
      exact ⟨l, fun _ => hl⟩
    · exact ⟨[], fun hq' => absurd hq' hq⟩
  exact ⟨fun q => (h' q).choose, fun q => (h' q).choose_spec⟩

theorem reachedBelow (qs : List I) (calls : I → List J) (ok : J → Prop)
    (h : ∀ z ∈ qs.flatMap calls, ok z) (q : I) (hq : q ∈ qs) :
    ∀ z ∈ calls q, ok z := by
  intro z hz
  exact h z (List.mem_flatMap.mpr ⟨q, hq, hz⟩)

end GI.LogSquared.Feedback.Local
