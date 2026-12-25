module

public import GITheory.Group.Linear.Clifford.Blocks

@[expose] public section

/-!
# Clifford theory for primitive linear groups

Every nonzero invariant subspace for a normal subgroup detects every
nonidentity element of its action. Also, whenever its image has more
elements than vectors, the whole commuting ring has at most as many
elements as vectors.
-/

namespace GI.Linear.Clifford

open Module

variable {A K V : Type*} [Group A] [Field K] [AddCommGroup V] [Module K V]
    {H : Subgroup (V ≃ₗ[K] V)} {σ : A →* (V ≃ₗ[K] V)}

theorem invariant_algebra (U : Submodule K V)
    (hu : ∀ a : A, ∀ x ∈ U, σ a x ∈ U) :
    ∃ W : Submodule (Family.algebra σ) V, W.restrictScalars K = U := by
  have hv (r : Family.algebra σ) (x : V) (hx : x ∈ U) : r.val x ∈ U := by
    have h (y : End K V) (hy : y ∈ Family.algebra σ) : ∀ v ∈ U, y v ∈ U := by
      refine Algebra.adjoin_induction (p := fun f _ => ∀ v ∈ U, f v ∈ U) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨a,rfl⟩ v hv
        exact hu a v hv
      · intro c v hv
        rw [Module.algebraMap_end_apply]
        exact U.smul_mem c hv
      · exact fun _ _ _ _ hf hg v hv => U.add_mem (hf v hv) (hg v hv)
      · exact fun _ _ _ _ hf hg v hv => hf _ (hg v hv)
    exact h r.val r.property x hx
  exact ⟨⟨U.toAddSubmonoid,hv⟩,rfl⟩

theorem copies {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Finite M]
    (S : Submodule R M) [IsSimpleModule R S] (hc : isotypicComponent R M S = ⊤) :
    ∃ r, Nonempty (M ≃ₗ[R] (Fin r → S)) := by
  have : IsSemisimpleModule R M :=
    IsSemisimpleModule.congr (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ hc.symm))
  let : Module.Finite R M := Module.Finite.of_finite
  exact (IsIsotypicOfType.of_isotypicComponent_eq_top hc).linearEquiv_fun

namespace Normalized

variable [Finite V] (h : Normalized σ H) (hp : Primitive H)
include h hp

theorem unique : Subsingleton (Parts σ) := by
  by_contra! hn
  let e := (Finite.equivFin (Parts σ)).symm
  exact (hp.2 _ Finite.one_lt_card).false
    (h.blocks e hp.1 (Classical.arbitrary (Parts σ)))

theorem homogeneous (S : Submodule (Family.algebra σ) V)
    [IsSimpleModule (Family.algebra σ) S] :
    isotypicComponent (Family.algebra σ) V S = ⊤ := by
  let C : Parts σ := ⟨_,S,inferInstance,rfl⟩
  have he : C.val.restrictScalars K = ⊤ := by
    have hc : Nontrivial (C.val.restrictScalars K) := show Nontrivial C.val from
      Submodule.nontrivial_iff_ne_bot.mpr (bot_lt_isotypicComponent S).ne'
    refine (hp.1.invariant _ ?_).resolve_left (Submodule.nontrivial_iff_ne_bot.mp hc)
    intro g x hx
    have hm : g.val x ∈ (h.go g C).val := (h.go_mem _ _ _).mpr ⟨_,hx,rfl⟩
    rw [(h.unique hp).elim (h.go g C) C] at hm
    exact hm
  rw [← Submodule.restrictScalars_top K (Family.algebra σ) V] at he
  exact Submodule.restrictScalars_injective K _ _ he

theorem small_centralizer (hl : Nat.card V < Nat.card σ.range) :
    Nat.card (End (Family.algebra σ) V) ≤ Nat.card V := by
  have := hp.1.nontrivial
  obtain ⟨S,hS⟩ := IsAtomic.exists_atom (Submodule (Family.algebra σ) V)
  have := isSimpleModule_iff_isAtom.mpr hS
  exact (Balance.of_component S (h.homogeneous hp S)).resolve_left
    (not_le_of_gt (hl.trans_le (Family.card_le_algebra σ)))

theorem detect_simple (S : Submodule (Family.algebra σ) V)
    [IsSimpleModule (Family.algebra σ) S] (a : A)
    (ha : ∀ x ∈ S, σ a x = x) : σ a = 1 := by
  have hc := h.homogeneous hp S
  obtain ⟨r,⟨e⟩⟩ := copies S hc
  apply LinearEquiv.ext
  intro x
  apply e.injective
  change e (Family.op σ a • x) = e x
  rw [map_smul]
  exact funext fun i => Subtype.ext (ha _ (e x i).property)

theorem detect (U : Submodule K V) (hu : ∀ a : A, ∀ x ∈ U, σ a x ∈ U)
    (hne : U ≠ ⊥) (a : A) (ha : ∀ x ∈ U, σ a x = x) : σ a = 1 := by
  obtain ⟨W,rfl⟩ := invariant_algebra U hu
  have hw : W ≠ ⊥ := by
    intro he
    exact hne (by rw [he,Submodule.restrictScalars_bot])
  obtain ⟨S,hS,hle⟩ := IsAtomic.eq_bot_or_exists_atom_le W |>.resolve_left hw
  have := isSimpleModule_iff_isAtom.mpr hS
  exact h.detect_simple hp S a fun x hx => ha x (hle hx)

end Normalized
end GI.Linear.Clifford
