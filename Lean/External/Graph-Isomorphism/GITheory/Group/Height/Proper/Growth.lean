module

public import GITheory.Group.Height.Proper.Seed
public import GITheory.Group.Cover

@[expose] public section

/-!
# Large index growth from a single detected root

Suppose a subgroup contains the two seed elements. If it is proper in
a simple group, some conjugate of the unit root lies outside it. Adjoin
the conjugator. On the cosets in this larger subgroup the root acts
nontrivially. Its whole additive group therefore embeds in the coset
action, forcing the index to be at least half the field size.
-/

namespace GI.Height.Proper.Seed

open Subgroup Function

variable {T F : Type*} [Group T] [Field F] [Finite T] [Finite F]
    (s : Seed T F) {K L : Subgroup T}

theorem relative (hu : s.u 1 ∈ L) (hd : s.d ∈ L)
    (x : T) (hx : x ∈ L) (he : x * s.u 1 * x⁻¹ ∉ K) :
    Nat.card F ^ 3 ≤ K.relIndex L ^ 5 := by
  let U := K.subgroupOf L
  let X := L ⧸ U
  let f := MulAction.toPermHom L X
  let r := s.restrict L hu hd
  have hn : f (r.u 1) ≠ 1 := by
    intro hf
    have hc : r.u 1 ∈ U.normalCore := by
      rw [U.normalCore_eq_ker]
      exact hf
    exact he (hc ⟨x,hx⟩)
  have h := r.image f hn
  have hi : EmbedsSym (Nat.card X) (Equiv.Perm X) :=
    ⟨(Finite.equivFin X).permCongrHom.toMonoidHom,(Finite.equivFin X).permCongrHom.injective⟩
  have hs : Nat.card F ≤ 2 * K.relIndex L := hi.field_size h (by decide)
  have hh := Nat.card_le_card_of_injective _ (r.detect f hn)
  rw [Nat.card_perm] at hh
  change Nat.card F ≤ (K.relIndex L).factorial at hh
  by_cases hlarge : 3 ≤ K.relIndex L
  · have h8 : 2^3 ≤ (K.relIndex L)^2 :=
      le_trans (by decide : 2^3 ≤ 3^2) (Nat.pow_le_pow_left hlarge _)
    apply (Nat.pow_le_pow_left hs 3).trans
    rw [mul_pow,show 5 = 2+3 by decide,pow_add]
    exact Nat.mul_le_mul_right _ h8
  have h2 := hh.trans (Nat.factorial_le (show K.relIndex L ≤ 2 by omega))
  have hp : 1 < Nat.card F := Finite.one_lt_card
  have h3 : 2 ≤ K.relIndex L := by
    by_contra! he'
    have h1 := hh.trans (Nat.factorial_le (show K.relIndex L ≤ 1 by omega))
    exact hp.not_ge h1
  exact (Nat.pow_le_pow_left h2 3).trans
    ((show (Nat.factorial 2)^3 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left h3 5))

variable [IsSimpleGroup T]

theorem step (K : Subgroup T) (hu : s.u 1 ∈ K) (hd : s.d ∈ K) (hk : K ≠ ⊤) :
    ∃ x : T, K < K ⊔ listGroup [x] ∧ Nat.card F ^ 3 ≤ (K.relIndex (K ⊔ listGroup [x])) ^ 5 := by
  have he : ∃ x : T, x * s.u 1 * x⁻¹ ∉ K := by
    by_contra! h
    have hc : s.u 1 ∈ K.normalCore := h
    have hb : K.normalCore = ⊥ :=
      (normalCore_normal K).eq_bot_or_eq_top.resolve_right fun e =>
        hk (top_unique (e ▸ K.normalCore_le))
    exact s.one_ne (mem_bot.mp (hb ▸ hc))
  obtain ⟨x,hx⟩ := he
  let L := K ⊔ listGroup [x]
  have hkl : K ≤ L := le_sup_left
  have hxl : x ∈ L := (show listGroup [x] ≤ L from le_sup_right)
    (subset_closure (show x ∈ [x] by simp))
  have hlt : K < L := lt_of_le_not_ge hkl fun hl =>
    hx (K.mul_mem (K.mul_mem (hl hxl) hu) (K.inv_mem (hl hxl)))
  exact ⟨x,hlt,s.relative (hkl hu) (hkl hd) x hxl hx⟩

/-- Each additional generator pays at least the three-fifths power
of the field size, including in the case of index two. -/
theorem extend (K : Subgroup T) (hu : s.u 1 ∈ K) (hd : s.d ∈ K) :
    ∃ xs : List T, K ⊔ listGroup xs = ⊤ ∧ (Nat.card F ^ 3) ^ xs.length ≤ K.index ^ 5 := by
  by_cases ht : K = ⊤
  · exact ⟨[],by rw [ht,top_sup_eq],by simp [ht]⟩
  obtain ⟨x,hlt,he⟩ := s.step K hu hd ht
  obtain ⟨xs,hg,hb⟩ := extend _ (hlt.le hu) (hlt.le hd)
  refine ⟨[x] ++ xs,by rw [listGroup_append,← sup_assoc,hg],?_⟩
  rw [List.length_append,List.length_singleton,pow_add,pow_one]
  exact (Nat.mul_le_mul he hb).trans_eq (by rw [← mul_pow,relIndex_mul_index hlt.le])
termination_by K.index
decreasing_by exact index_strictAnti hlt

include s in
theorem generators_sharp {b : ℕ} (ht : Nat.card T ≤ Nat.card F ^ b) :
    ∃ xs : List T, listGroup xs = ⊤ ∧ 3 * xs.length ≤ 6 + 5*b := by
  let K := listGroup [s.u 1,s.d]
  have hu : s.u 1 ∈ K := subset_closure (show s.u 1 ∈ [s.u 1,s.d] by simp)
  have hd : s.d ∈ K := subset_closure (show s.d ∈ [s.u 1,s.d] by simp)
  obtain ⟨xs,hg,hb⟩ := s.extend K hu hd
  have hk : K.index ≤ Nat.card T := Nat.le_of_dvd Nat.card_pos K.index_dvd_card
  have he := hb.trans (Nat.pow_le_pow_left (hk.trans ht) _)
  rw [← pow_mul,← pow_mul] at he
  have hx := (Nat.pow_le_pow_iff_right (Finite.one_lt_card (α := F))).mp he
  refine ⟨[s.u 1,s.d] ++ xs,by rw [listGroup_append]; exact hg,?_⟩
  rw [List.length_append]
  simp only [List.length_cons,List.length_nil]
  omega

include s in
theorem generators {b : ℕ} (ht : Nat.card T ≤ Nat.card F ^ b) :
    ∃ xs : List T, listGroup xs = ⊤ ∧ xs.length ≤ 2 + 2*b := by
  obtain ⟨xs,hg,hb⟩ := s.generators_sharp ht
  exact ⟨xs,hg,by omega⟩

end GI.Height.Proper.Seed
