module

public import GITheory.Group.Height.Outer.Wilson.Kernel.Tail

@[expose] public section

/-!
# Centralizers of torus subgroups

Peel off an initial root in an ordered expression for a fixed point.
If the torus subgroup acts trivially on this root then the residual
product is fixed. Otherwise the root component already belongs to
the remaining subgroup by the fixed-coset argument. This describes
all fixed points, with no hypothesis of unique root coordinates.
-/

namespace GI.Wilson.RootData.Side

open Subgroup

variable {G I F : Type*} [Group G] [Field F] [LinearOrder I] {H U : Subgroup G}
    {X : I → Subgroup G} {τ : F ≃+* F} {w : RootData H X τ}
    {P : I → Prop} (c : w.Side P U)

include c

theorem le {i : I} (hi : P i) : X i ≤ U :=
  by rw [← c.gen]; exact le_iSup_of_le i (le_iSup_of_le hi le_rfl)

variable [Finite G]

private theorem fixed_tail (K : Set H) (L : Subgroup G)
    (hl : ∀ i, P i → (∀ h ∈ K, w.χ i h = 1) → X i ≤ L)
    (s : Finset I) (t : Tail P s) (u : G) (hu : u ∈ span X s)
    (hf : ∀ h ∈ K, h.val * u * h.val⁻¹ = u) : u ∈ L := by
  induction s using Finset.induction_on_min generalizing u with
  | empty =>
    have he : span X ∅ ≤ L := iSup_le fun i => iSup_le fun hi =>
      (Finset.notMem_empty i hi).elim
    exact he hu
  | insert i s hi ih =>
    obtain ⟨x,hx,y,hy,rfl⟩ := c.peel t hi hu
    by_cases h : ∀ h ∈ K, w.χ i h = 1
    · refine L.mul_mem (hl i (t.sub i (Finset.mem_insert_self _ _)) h hx)
        (ih (t.next hi) y hy ?_)
      intro a ha
      have he : MulAut.conj a.val (x*y) = x*y := hf a ha
      rw [map_mul,MulAut.conj_apply,w.fixes i a (h a ha) hx] at he
      exact mul_left_cancel he
    push Not at h
    obtain ⟨a,ha,hn⟩ := h
    have he : MulAut.conj a.val (x*y) = x*y := hf a ha
    rw [map_mul] at he
    have hd : x⁻¹ * MulAut.conj a.val x = y * (MulAut.conj a.val y)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq,mul_assoc,he,inv_mul_cancel_left]
    have hm : x ∈ span X s := by
      refine w.coset_fixed i a hn (span X s) (w.span_stable s a) x hx ?_
      change x⁻¹ * MulAut.conj a.val x ∈ span X s
      rw [hd]
      exact (span X s).mul_mem hy ((span X s).inv_mem (w.span_stable s a y hy))
    exact ih (t.next hi) _ ((span X s).mul_mem hm hy) hf

variable [Finite I]

theorem fixed (K : Set H) (L : Subgroup G)
    (hl : ∀ i, P i → (∀ h ∈ K, w.χ i h = 1) → X i ≤ L)
    {u : G} (hu : u ∈ U) (hf : ∀ h ∈ K, h.val * u * h.val⁻¹ = u) : u ∈ L := by
  classical
  let _ := Fintype.ofFinite I
  let s := Finset.univ.filter P
  have hs (i : I) : i ∈ s ↔ P i := by simp [s]
  have ht : Tail P s := ⟨fun i => (hs i).mp,fun _ _ j hj _ => (hs j).mpr hj⟩
  have hle : U ≤ span X s := by
    rw [← c.gen]
    exact iSup_le fun i => iSup_le fun hi => root_le ((hs i).mpr hi)
  exact c.fixed_tail K L hl s ht u (hle hu) hf

theorem centralizer (hn : ∀ i, P i → ∃ h, w.χ i h ≠ 1)
    (u : G) (hu : u ∈ U) (hc : ∀ h ∈ H, h*u = u*h) : u = 1 := by
  refine Subgroup.mem_bot.mp (c.fixed Set.univ ⊥ ?_ hu
    (fun h _ => mul_inv_eq_iff_eq_mul.mpr (hc _ h.property)))
  intro i hi hf
  obtain ⟨h,hh⟩ := hn i hi
  exact (hh (hf h trivial)).elim

theorem fixed_iff {i : I} (hi : P i) {u : G} (hu : u ∈ U) :
    u ∈ X i ↔ ∀ h : H, w.χ i h = 1 → h.val * u * h.val⁻¹ = u := by
  refine ⟨fun hm h hh => w.fixes i h hh hm,fun hf => ?_⟩
  refine c.fixed {h | w.χ i h = 1} (X i) ?_ hu hf
  intro j hj h
  by_cases he : i = j
  · rw [he]
  obtain ⟨k,hk,hk'⟩ := c.sep i j hi hj he
  exact (hk' (h k hk)).elim

theorem stabilizer {u : G} (hu : u ∈ U) (hn : u ≠ 1) :
    ∃ i, P i ∧ ∀ h : H, h.val * u * h.val⁻¹ = u → w.χ i h = 1 := by
  by_contra he
  refine hn (Subgroup.mem_bot.mp (c.fixed {h | h.val * u * h.val⁻¹ = u} ⊥
    ?_ hu (fun _ hh => hh)))
  exact fun i hi hh => (he ⟨i,hi,hh⟩).elim

end GI.Wilson.RootData.Side
