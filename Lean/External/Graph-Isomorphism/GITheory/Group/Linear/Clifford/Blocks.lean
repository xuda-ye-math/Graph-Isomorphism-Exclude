module

public import GITheory.Group.Linear.Clifford.Transport

@[expose] public section

/-!
# The isotypic components as a system of imprimitivity

The sum of the components is nonzero and invariant under the
normalizer. Irreducibility makes it all of the module. The directness
of the sum holds even when the characteristic divides the group order.
-/

namespace GI.Linear.Clifford

theorem sum_injective {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {t : ℕ} (e : Fin t ≃ isotypicComponents R V) :
    Function.Injective (fun x : ∀ i, (e i).val => ∑ i, (x i).val) := by
  intro x y he
  change (∑ i, (x i).val) = ∑ i, (y i).val at he
  funext i
  apply Subtype.ext
  apply sub_eq_zero.mp
  refine Submodule.disjoint_def.mp (sSupIndep_isotypicComponents R V (e i).property) _
    ((e i).val.sub_mem (x i).property (y i).property) ?_
  have hs : ∑ j ∈ Finset.univ.erase i, ((y j).val - (x j).val) =
      (x i).val - (y i).val := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),Finset.sum_sub_distrib,← he,
      sub_self,zero_sub,neg_sub]
  rw [← hs]
  apply Submodule.sum_mem
  intro j hj
  have hn : (e j).val ≠ (e i).val :=
    fun h => (Finset.mem_erase.mp hj).1 (e.injective (Subtype.ext h))
  exact Submodule.mem_sSup_of_mem (s := (e j).val) (S := isotypicComponents R V \ {(e i).val})
    ⟨(e j).property,hn⟩
    ((e j).val.sub_mem (y j).property (x j).property)

variable {A K V : Type*} [Group A] [Field K] [AddCommGroup V] [Module K V]
    {H : Subgroup (V ≃ₗ[K] V)} {σ : A →* (V ≃ₗ[K] V)}

namespace Normalized

attribute [local instance] RingHomInvPair.of_ringEquiv

abbrev Parts (σ : A →* (V ≃ₗ[K] V)) := isotypicComponents (Family.algebra σ) V

variable (h : Normalized σ H)

noncomputable def go (g : H) (C : Parts σ) : Parts σ :=
  ⟨_,components_map (h.semilinear g) C.property⟩

theorem go_mem (g : H) (C : Parts σ) (x : V) :
    x ∈ (h.go g C).val ↔ ∃ y ∈ C.val, g.val y = x := Iff.rfl

theorem go_one (C : Parts σ) : h.go 1 C = C := by
  apply Subtype.ext
  ext x
  rw [h.go_mem]
  exact ⟨fun ⟨_,hy,hx⟩ => (show _ = x from hx) ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩

theorem go_mul (g k : H) (C : Parts σ) : h.go (g*k) C = h.go g (h.go k C) := by
  apply Subtype.ext
  ext x
  rw [h.go_mem,h.go_mem]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨k.val y, (h.go_mem _ _ _).mpr ⟨_,hy,rfl⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := (h.go_mem _ _ _).mp hy
    exact ⟨_,hz,rfl⟩

noncomputable def perm : H →* Equiv.Perm (Parts σ) where
  toFun g := {
    toFun := h.go g
    invFun := h.go g⁻¹
    left_inv C := by rw [← h.go_mul,inv_mul_cancel,h.go_one]
    right_inv C := by rw [← h.go_mul,mul_inv_cancel,h.go_one] }
  map_one' := Equiv.ext h.go_one
  map_mul' g k := Equiv.ext (h.go_mul g k)

variable {t : ℕ} (e : Fin t ≃ Parts σ)

abbrev space (i : Fin t) : Submodule K V := (e i).val.restrictScalars K

noncomputable def action : H →* Equiv.Perm (Fin t) :=
  e.symm.permCongrHom.toMonoidHom.comp h.perm

theorem move (g : H) (i : Fin t) (x : space e i) :
    g.val x.val ∈ space e (h.action e g i) := by
  change _ ∈ (e (e.symm (h.go g (e.symm.symm i)))).val
  rw [e.apply_symm_apply]
  exact (h.go_mem _ _ _).mpr ⟨x.val,x.property,rfl⟩

def add : (∀ i, space e i) →ₗ[K] V where
  toFun x := ∑ i, (x i).val
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum]

theorem add_range (i : Fin t) : space e i ≤ (add e).range := by
  intro x hx
  refine ⟨Pi.single i ⟨x,hx⟩,?_⟩
  change ∑ j, ((Pi.single i ⟨x,hx⟩ : ∀ u, space e u) j).val = x
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    rfl),Pi.single_eq_same]

include h in
theorem add_surjective (hir : Irreducible H.subtype) (C : Parts σ) :
    Function.Surjective (add e) := by
  apply LinearMap.range_eq_top.mp
  have hi : ∀ g : H, ∀ x ∈ (add e).range, H.subtype g x ∈ (add e).range := by
    rintro g _ ⟨x,rfl⟩
    change g.val (∑ i, (x i).val) ∈ _
    rw [map_sum]
    exact Submodule.sum_mem _ fun i _ => add_range e _ (h.move e g i (x i))
  refine (hir.invariant _ hi).resolve_left ?_
  intro hb
  obtain ⟨i,rfl⟩ := e.surjective C
  have he : space e i = ⊥ := bot_unique ((add_range e i).trans hb.le)
  have hn : Nontrivial (space e i) := inferInstanceAs (Nontrivial (e i).val)
  exact (Submodule.nontrivial_iff_ne_bot.mp hn) he

noncomputable def blocks (hir : Irreducible H.subtype) (C : Parts σ) : Blocks H t where
  space := space e
  nontrivial i := inferInstanceAs (Nontrivial (e i).val)
  sum := ⟨sum_injective e,h.add_surjective e hir C⟩
  perm := h.action e
  move := h.move e

end Normalized
end GI.Linear.Clifford
