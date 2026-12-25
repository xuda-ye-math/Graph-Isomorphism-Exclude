module

public import GITheory.Auxiliary.SingleExponential.Central.Atlas

@[expose] public section

/-!
# Connecting the cuts by one equivariant family of blocks

Across an insertion there is at most one permutation fixing the earlier
cut and agreeing with the ratio of the representatives off the later cut.
This criterion is invariant under change of representatives. Multiple
edges into the same summand are allowed.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Cut

open Equiv GI.Position.Batches.Mixed

variable {X : Type} [DecidableEq X] [Fintype X] {K : Subgroup (Perm X)}

namespace Atlas

variable (T : Atlas K)

structure Edge (i j : T.J) (w : K) : Prop where
  adjacent : ∃ x ∉ T.part i, T.part j = insert x (T.part i)
  fixed : ∀ x ∈ T.part i, w.val x = x
  agrees : ∀ x ∉ T.part j, w.val x = (T.r i * (T.r j)⁻¹).val x

variable {T} {i j : T.J} {w v : K}

theorem Edge.unique (h : T.Edge i j w) (e : T.Edge i j v) : w = v := by
  obtain ⟨x,_,hx⟩ := h.adjacent
  have he (y : X) (hy : y ≠ x) : w.val y = v.val y := by
    by_cases ht : y ∈ T.part i
    · rw [h.fixed y ht,e.fixed y ht]
    have hn : y ∉ T.part j := by simp [hx,hy,ht]
    rw [h.agrees y hn,e.agrees y hn]
  apply Subtype.ext
  ext y
  by_cases hy : y = x
  · subst y
    obtain ⟨a,ha⟩ := v.val.surjective (w.val x)
    by_cases hax : a = x
    · exact hax ▸ ha.symm
    exact False.elim (hax (w.val.injective ((he a hax).trans ha)))
  exact he y hy

theorem Edge.translate (h : T.Edge i j w) (g : K) :
    T.Edge (T.shift.act i g) (T.shift.act j g) ((T.step i g)⁻¹ * w * T.step j g) := by
  refine ⟨by simpa only [part_shift] using h.adjacent,?_,?_⟩
  · intro x hx
    rw [part_shift] at hx
    obtain ⟨y,_,hy⟩ := h.adjacent
    have hx' : x ∈ T.part j := by rw [hy]; exact Finset.mem_insert_of_mem hx
    rw [Subgroup.coe_mul,Perm.mul_apply,T.step_on _ _ hx',Subgroup.coe_mul,Perm.mul_apply,
      h.fixed _ hx,Subgroup.coe_inv]
    exact Perm.inv_eq_iff_eq.mpr (T.step_on _ _ hx).symm
  intro x hx
  rw [part_shift] at hx
  have hn := mt (independent.fixed _ (T.ratio j g).property x).mp hx
  have he : (T.r i * (T.r j)⁻¹).val ((T.step j g).val x) =
      (T.r i * g * (T.r (T.shift.act j g))⁻¹).val x := by
    rw [T.step_off _ _ hx,← Perm.mul_apply,← Subgroup.coe_mul]
    simp only [mul_assoc,inv_mul_cancel_left]
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Perm.mul_apply,Perm.mul_apply,
    Perm.inv_eq_iff_eq]
  rw [h.agrees _ (by rw [T.step_off _ _ hx]; exact hn),he]
  have ha : w.val ((T.step j g).val x) ∉ T.part i := by
    intro hm
    have hh := w.val.injective (h.fixed _ hm)
    have hb : w.val ((T.step j g).val x) ∈ T.part j := by
      obtain ⟨y,_,hy⟩ := h.adjacent
      rw [hy]
      exact Finset.mem_insert_of_mem hm
    rw [hh,T.step_off _ _ hx] at hb
    exact hn hb
  have hh := h.agrees ((T.step j g).val x) (by rw [T.step_off _ _ hx]; exact hn)
  rw [hh,he] at ha
  have hy : (T.r (T.shift.act i g) * (T.r (T.shift.act j g))⁻¹).val x ∉ T.part i := by
    apply mt (independent.fixed _ (T.ratio i g).property _).mpr
    change (T.r i * g * (T.r (T.shift.act i g))⁻¹).val _ ∉ _
    rw [← Perm.mul_apply,← Subgroup.coe_mul]
    simpa only [mul_assoc,inv_mul_cancel_left] using ha
  rw [T.step_off _ _ hy,← Perm.mul_apply,← Subgroup.coe_mul]
  simp only [mul_assoc,inv_mul_cancel_left]

variable (T)

theorem connected (P : T.J → Prop) (base : P T.start)
    (step : ∀ i j w, T.Edge i j w → P i → P j) (j : T.J) : P j := by
  have visit : ∀ A, Reach K A → ∀ j, T.part j = A → P j := by
    intro A h
    induction h with
    | empty => exact fun j e => (T.start_iff.mpr e) ▸ base
    | @add A x hr hx _ ih =>
      intro j hj
      let i := T.point A hr (T.r j)
      have hi : T.part i = A := T.region _ _ _
      have hg : (T.r i * (T.r j)⁻¹).val ∈ group K A := by
        have ht := (group K A).inv_mem (T.belongs A hr (T.r j))
        rw [← Subgroup.coe_inv,mul_inv_rev,inv_inv] at ht
        exact ht
      let u : group K A := ⟨_,hg⟩
      refine step i j (remaining K A u) ⟨⟨x,by rwa [hi],by rwa [hi]⟩,?_,?_⟩ (ih i hi)
      · intro y hy
        rw [hi] at hy
        exact on u hy
      intro y hy
      rw [hj] at hy
      exact off u (fun h => hy (Finset.mem_insert_of_mem h))
  exact visit _ (T.reachable j) j rfl

end Atlas
end GI.Auxiliary.SingleExponential.Central.Cut
