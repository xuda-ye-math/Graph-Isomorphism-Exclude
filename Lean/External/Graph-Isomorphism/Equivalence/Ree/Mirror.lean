module

public import Equivalence.Ree.Edges

@[expose] public section

/-!
# The negative simple operators

Reversing weights fixes the Cartan coordinates. It preserves the short
module, so the positive-row tests also certify the negative operators.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag

variable {τ : Tag} {t : ReeTag} {K : Type} [Field K] {J : Type}

def mirror (v : RootModule τ K) : RootModule τ K :=
  ((numbering τ).read K).symm (Geck.flip (base τ) K ((numbering τ).read K v))

theorem mirror_left (v : RootModule τ K) (i : Fin τ.rank) :
    cartanAt (mirror v) i = cartanAt v i := by
  rw [← read_left (numbering τ), mirror, LinearEquiv.apply_symm_apply, Geck.flip_left, read_left]

theorem mirror_right (v : RootModule τ K) (α : Fin τ.rank → ℤ) :
    rootAt (mirror v) α = rootAt v (-α) := by
  by_cases h : IsRoot τ α
  · obtain ⟨k, hk⟩ := (numbering τ).roots.surjective ⟨α, h⟩
    have hc : (numbering τ).coord k = α := congrArg Subtype.val hk
    subst α
    rw [← read_right (numbering τ), mirror, LinearEquiv.apply_symm_apply,
      Geck.flip_right, read_right, Numbering.coord_neg]
  · have hn : ¬IsRoot τ (-α) := fun hh => h (by simpa using IsRoot.neg hh)
    rw [rootAt, rootAt, dite_eq_right h, dite_eq_right hn]

theorem mirror_y (v : RootModule τ K) (i : Fin τ.rank) (a : K) :
    mirror (yOp τ K i a v) = xOp τ K i a (mirror v) := by
  apply ((numbering τ).read K).injective
  simp only [mirror, LinearEquiv.apply_symm_apply, Numbering.read_xOp, Numbering.read_yOp,
    Geck.negative, mul_apply_eq_comp, Geck.flip_twice]

def reversed (v : t.shortModule K) : t.shortModule K := by
  refine ⟨mirror v.val, ?_⟩
  have hv := v.property
  simp only [shortModule_eq_supported, Finsupp.mem_supported'] at hv ⊢
  rintro (i | ⟨α, ha⟩) hn
  · exact (mirror_left v.val i).trans (hv (.inl i) hn)
  · have hne : Sum.inr ⟨-α, IsRoot.neg ha⟩ ∉ t.shortLabels := by
      change t.lengthParam (-α) ≠ 1
      rw [lengthParam, quadForm_neg]
      exact hn
    have he := mirror_right v.val α
    rw [rootAt, rootAt, dite_eq_left ha, dite_eq_left (IsRoot.neg ha)] at he
    exact he.trans (hv _ hne)

def oppositeAt (τ : Tag) : Address τ → Address τ → Prop
  | .inl i, .inl j => i = j
  | .inr k, .inr l => ∀ j, -τ.rootCertificate.root k j = τ.rootCertificate.root l j
  | _, _ => False

theorem entry_mirror (v : RootModule τ K) {k l : Address τ} (h : oppositeAt τ k l) :
    entry (mirror v) k = entry v l := by
  cases k <;> cases l <;> simp only [oppositeAt] at h
  · exact (mirror_left v _).trans (congrArg _ h)
  · exact (mirror_right v _).trans (congrArg (rootAt v) (funext h))

theorem Frame.opposition (f : Frame t J) [CharP K t.prime] (r : J → J)
    (hr : ∀ j, oppositeAt t.tag (f.index j) (f.index (r j))) (hrr : Function.Involutive r)
    (i : Fin t.tag.rank) (a : K) (u : J → K) (j : J) :
    f.rep K (yElement i a) u j = f.rep K (xElement i a) (u ∘ r) (r j) := by
  obtain ⟨v, rfl⟩ := (f.read K).surjective u
  have he : f.read K v ∘ r = f.read K (reversed v) := by
    funext k
    rw [Function.comp_apply, f.read_apply, f.read_apply]
    exact (entry_mirror v.val (hr k)).symm
  rw [he, f.apply_entry, f.apply_entry]
  change entry (yOp _ _ i a v.val) _ = entry (xOp _ _ i a (mirror v.val)) _
  rw [← mirror_y, entry_mirror _ (hr (r j)), hrr j]

end GI.Equivalence.Ree
