module

public import GIReduce.Bound.Ordinary.Enlarge.Side

@[expose] public section

/-!
# Transferring a perfect layer through the intrinsic row quotient

On a full row the source group used by the kernel test is isomorphic
to the whole row group. Transport the minimal layer into this quotient
and descend the coordinate map through the quotient by the layer.
-/

namespace GI.Faithful.Linked

open GI.Height

variable {P S T : Type} [Group P] [Group S] [Group T]

theorem carry_core (D : Subgroup P) (e : S ≃* P)
    (h : ∀ N : Subgroup P, N.Normal → N ≠ ⊥ → D ≤ N)
    (N : Subgroup S) (hn : N.Normal) (hne : N ≠ ⊥) : D.map e.symm.toMonoidHom ≤ N := by
  have hm : N.map e.toMonoidHom ≠ ⊥ := by
    intro he
    have hk : N ≤ e.toMonoidHom.ker := (Subgroup.map_eq_bot_iff _).mp he
    rw [(MonoidHom.ker_eq_bot_iff e.toMonoidHom).mpr e.injective] at hk
    exact hne (bot_unique hk)
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨u,hu,he⟩ := h _ (hn.map _ e.surjective) hm hg
  rw [← he]
  exact (e.symm_apply_apply u).symm ▸ hu

theorem descend_core (D : Subgroup P) [D.Normal] [Group.IsPerfect D] (e : S ≃* P)
    (h : ∀ N : Subgroup P, N.Normal → N ≠ ⊥ → D ≤ N)
    (f : S →* T) (hf : Function.Surjective f)
    (hk : ∀ K : Subgroup S, Group.IsPerfect K →
      (∀ N : Subgroup S, N.Normal → N ≠ ⊥ → K ≤ N) → K ≤ f.ker) :
    ∃ q : (P ⧸ D) →* T, Function.Surjective q := by
  have hp : Group.IsPerfect (D.map e.symm.toMonoidHom) :=
    Group.IsPerfect.ofSurjective (e.symm.toMonoidHom.subgroupMap_surjective D)
  apply kill_layer (f.comp e.symm.toMonoidHom) (hf.comp e.symm.surjective) D
  intro g hg
  exact hk _ hp (carry_core D e h) (Subgroup.mem_map_of_mem e.symm.toMonoidHom hg)

theorem image_potential [Finite P] [Finite T] (f : P →* T) (hf : Function.Surjective f)
    (ht : Nontrivial T) : potential T ≤ potential P :=
  potential.mono ht (image_measure f hf).1 (image_measure f hf).2

end GI.Faithful.Linked

