module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Rows
public import GITheory.Auxiliary.SingleExponential.Components.Covering.Crossing

@[expose] public section

/-!
# Transitive covering-tree invariants and large-level arithmetic

Provides the exact integer invariant `(b * t)^7 * t ≤ (u * n)^8` for the
PP 6·13 transitive covering tree, avoiding rational exponents and
integer-division rounding loss, together with the large-level budget
bound `b * (M')^16 ≤ m^16` under the square-root `Demand.Paid` bound
`A.n * A.size^2 ≤ 2^(3*s+1) * m^2`, and termination for the `t ≤ R`
subdivision threshold.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization

open GI.Auxiliary.SingleExponential.Components.Covering

/-- Mass and branching contract for one covering subdivision step of a level
with `b` nodes and `t` leaves per node, branching by `k ≥ 2^(8*s)` to produce
`b' = k * b` child nodes each covering `t'` leaves. -/
structure CoverStep (s b t k b' t' : ℕ) : Prop where
  threshold : 2 ^ (8 * s) ≤ k
  nodes : b' = k * b
  mass : k * t' ≤ 2 ^ s * t

/-- Root invariant: `(u * n)^7 * n ≤ (u * n)^8` whenever `1 ≤ u`. -/
theorem tree_invariant_root {u n : ℕ} (hu : 1 ≤ u) :
    (u * n) ^ 7 * n ≤ (u * n) ^ 8 := by
  have h : (u * n) ^ 8 = (u * n) ^ 7 * (u * n) := by ring
  rw [h]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left n hu)

/-- Subdivision step preserves `(b * t)^7 * t` with zero rounding loss. -/
theorem tree_invariant_step {s b t k b' t' : ℕ} (h : CoverStep s b t k b' t') :
    (b' * t') ^ 7 * t' ≤ (b * t) ^ 7 * t := by
  have hbt : b' * t' ≤ 2 ^ s * (b * t) := by
    calc
      b' * t' = k * b * t' := by rw [h.nodes]
      _ = b * (k * t') := by ring
      _ ≤ b * (2 ^ s * t) := Nat.mul_le_mul_left b h.mass
      _ = 2 ^ s * (b * t) := by ring
  have hpow : (b' * t') ^ 7 ≤ (2 ^ s * (b * t)) ^ 7 := Nat.pow_le_pow_left hbt 7
  have hmul : 2 ^ (8 * s) * ((b' * t') ^ 7 * t') ≤ 2 ^ (8 * s) * ((b * t) ^ 7 * t) := by
    calc
      2 ^ (8 * s) * ((b' * t') ^ 7 * t')
          ≤ k * ((b' * t') ^ 7 * t') := Nat.mul_le_mul_right _ h.threshold
      _ = (b' * t') ^ 7 * (k * t') := by ring
      _ ≤ (2 ^ s * (b * t)) ^ 7 * (2 ^ s * t) := Nat.mul_le_mul hpow h.mass
      _ = (2 ^ s) ^ 7 * 2 ^ s * ((b * t) ^ 7 * t) := by ring
      _ = 2 ^ (8 * s) * ((b * t) ^ 7 * t) := by
            rw [← pow_mul, ← pow_add]
            congr 2
            omega
  exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos (8 * s))

/-- Final singleton subdivision (`b' = b * t`, `t' = 1`) preserves the invariant. -/
theorem tree_invariant_single {b t : ℕ} (ht : 1 ≤ t) :
    ((b * t) * 1) ^ 7 * 1 ≤ (b * t) ^ 7 * t := by
  simpa only [mul_one] using Nat.le_mul_of_pos_right ((b * t) ^ 7) ht

/-- Strict subset shrink under `s ≥ 1` and `0 < t`, ensuring well-founded tree termination. -/
theorem cover_step_lt {s b t k b' t' : ℕ} (hs : 1 ≤ s) (ht : 0 < t)
    (h : CoverStep s b t k b' t') : t' < t := by
  have h1 : 2 ^ (7 * s) * t' ≤ t := by
    have hmul : 2 ^ s * (2 ^ (7 * s) * t') ≤ 2 ^ s * t := by
      calc
        2 ^ s * (2 ^ (7 * s) * t') = 2 ^ (8 * s) * t' := by
              rw [← mul_assoc, ← pow_add]
              congr 2
              omega
        _ ≤ k * t' := Nat.mul_le_mul_right t' h.threshold
        _ ≤ 2 ^ s * t := h.mass
    exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos s)
  have h2 : 2 ≤ 2 ^ (7 * s) := by
    have : 1 ≤ 7 * s := by omega
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (7 * s) := Nat.pow_le_pow_right (by decide) this
  by_contra hge
  have hle : t ≤ t' := Nat.le_of_not_lt hge
  have h3 : 2 * t ≤ 2 ^ (7 * s) * t' := Nat.mul_le_mul h2 hle
  omega

/-- From `(b * t)^7 * t ≤ B^8` with `1 ≤ t`, deduce `b^7 ≤ B^8`. -/
theorem nodes_pow7_le {b t B : ℕ} (ht : 1 ≤ t) (hinv : (b * t) ^ 7 * t ≤ B ^ 8) :
    b ^ 7 ≤ B ^ 8 := by
  have h1 : b ^ 7 ≤ (b * t) ^ 7 * t := by
    calc
      b ^ 7 = (b * 1) ^ 7 * 1 := by ring
      _ ≤ (b * t) ^ 7 * t := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left b ht) 7) ht
  exact h1.trans hinv

/-- Large-level same-letter recursion inequality `b * (M')^16 ≤ m^16` under
the square-root `Demand.Paid` bound `A * size^2 ≤ 2^(3*s+1) * m^2`,
`B ≤ A^2`, tree level bound `b^7 ≤ B^8`, request dimension
`M' ≤ 2^(D*s + D0) * size`, and `b ≥ 2^(C*s)` with `s ≥ 1` and
`5 * C ≥ 32 * D + 48 + 32 * D0 + 16`. -/
theorem large_level_same_budget {s A B b size m M' D D0 C : ℕ}
    (hs : 1 ≤ s)
    (hpaid : A * size ^ 2 ≤ 2 ^ (3 * s + 1) * m ^ 2)
    (hB : B ≤ A ^ 2)
    (hb7 : b ^ 7 ≤ B ^ 8)
    (hdim : M' ≤ 2 ^ (D * s + D0) * size)
    (hbig : 2 ^ (C * s) ≤ b)
    (hC : 32 * D + 48 + 32 * D0 + 16 ≤ 5 * C) :
    b * M' ^ 16 ≤ m ^ 16 := by
  have hb_pos : 0 < b := lt_of_lt_of_le (Nat.two_pow_pos (C * s)) hbig
  have hB8 : B ^ 8 ≤ A ^ 16 := by
    calc
      B ^ 8 ≤ (A ^ 2) ^ 8 := Nat.pow_le_pow_left hB 8
      _ = A ^ 16 := by ring
  have hbA : b ^ 7 ≤ A ^ 16 := hb7.trans hB8
  have hexp : (32 * D + 48) * s + (32 * D0 + 16) ≤ 5 * (C * s) := by
    have hmul : (32 * D + 48 + 32 * D0 + 16) * s ≤ 5 * C * s := Nat.mul_le_mul_right s hC
    have hlin : (32 * D + 48) * s + (32 * D0 + 16) ≤ (32 * D + 48 + 32 * D0 + 16) * s := by
      have : 32 * D0 + 16 ≤ (32 * D0 + 16) * s := Nat.le_mul_of_pos_right _ hs
      nlinarith
    calc
      (32 * D + 48) * s + (32 * D0 + 16)
          ≤ (32 * D + 48 + 32 * D0 + 16) * s := hlin
      _ ≤ 5 * C * s := hmul
      _ = 5 * (C * s) := by ring
  have hpow5 : 2 ^ ((32 * D + 48) * s + (32 * D0 + 16)) ≤ b ^ 5 := by
    calc
      2 ^ ((32 * D + 48) * s + (32 * D0 + 16))
          ≤ 2 ^ (5 * (C * s)) := Nat.pow_le_pow_right (by decide) hexp
      _ = (2 ^ (C * s)) ^ 5 := by rw [mul_comm 5, pow_mul]
      _ ≤ b ^ 5 := Nat.pow_le_pow_left hbig 5
  have h32 : b ^ 7 * M' ^ 32 ≤ b ^ 5 * (m ^ 16) ^ 2 := by
    calc
      b ^ 7 * M' ^ 32
          ≤ A ^ 16 * (2 ^ (D * s + D0) * size) ^ 32 :=
            Nat.mul_le_mul hbA (Nat.pow_le_pow_left hdim 32)
      _ = (2 ^ (D * s + D0)) ^ 32 * (A * size ^ 2) ^ 16 := by ring
      _ ≤ (2 ^ (D * s + D0)) ^ 32 * (2 ^ (3 * s + 1) * m ^ 2) ^ 16 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpaid 16)
      _ = (2 ^ (D * s + D0)) ^ 32 * (2 ^ (3 * s + 1)) ^ 16 * (m ^ 16) ^ 2 := by ring
      _ = 2 ^ ((32 * D + 48) * s + (32 * D0 + 16)) * (m ^ 16) ^ 2 := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
            congr 2
            ring
      _ ≤ b ^ 5 * (m ^ 16) ^ 2 := Nat.mul_le_mul_right _ hpow5
  have hsq : (b * M' ^ 16) ^ 2 ≤ (m ^ 16) ^ 2 := by
    have hmul : b ^ 5 * (b * M' ^ 16) ^ 2 ≤ b ^ 5 * (m ^ 16) ^ 2 := by
      have : b ^ 5 * (b * M' ^ 16) ^ 2 = b ^ 7 * M' ^ 32 := by ring
      rwa [this]
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hb_pos)
  by_contra hgt
  have hlt : m ^ 16 < b * M' ^ 16 := Nat.lt_of_not_ge hgt
  have : (m ^ 16) ^ 2 < (b * M' ^ 16) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
  omega

/-- Large-level request count `2^s * b^2 ≤ b^3` whenever `2^s ≤ b`. -/
theorem large_level_count {s b : ℕ} (h : 2 ^ s ≤ b) :
    2 ^ s * b ^ 2 ≤ b ^ 3 := by
  calc
    2 ^ s * b ^ 2 ≤ b * b ^ 2 := Nat.mul_le_mul_right _ h
    _ = b ^ 3 := by ring

/-- Concrete `CoverStep` built directly from `Covering.Crossing` (`reaches`, `width`, `mass`)
for a subgroup `K ≤ H` of a group `G` acting faithfully on `Fin s`, with next lower
subgroup `K ⊓ J ≤ J` preserving `K.relIndex J`. -/
theorem crossing_cover_step {G : Type*} [Group G] {s : ℕ}
    (π : G →* Equiv.Perm (Fin s)) (hi : Function.Injective π)
    (H K : Subgroup G) {R : ℕ}
    (hR : 2 ^ (8 * s) ≤ R) (hr : R ≤ K.relIndex H) :
    ∃ (J : Subgroup G) (k : ℕ), J ≤ H ∧
      (K ⊓ J).relIndex J = K.relIndex J ∧
      CoverStep s H.index (K.relIndex H) k J.index (K.relIndex J) ∧
      k ≤ max 1 (s ^ 2) * R := by
  have aux : ∀ (J' : Subgroup H),
      R ≤ J'.index →
      J'.index ≤ max 1 (s ^ 2) * R →
      (K.subgroupOf H).relIndex J' * J'.index ≤ 2 ^ s * (K.subgroupOf H).index →
      ∃ (J : Subgroup G) (k : ℕ), J ≤ H ∧
        (K ⊓ J).relIndex J = K.relIndex J ∧
        CoverStep s H.index (K.relIndex H) k J.index (K.relIndex J) ∧
        k ≤ max 1 (s ^ 2) * R := by
    intro J' hreach0 hwid hmass0
    let J : Subgroup G := J'.map H.subtype
    have hJH : J ≤ H := by
      rintro _ ⟨g, _, rfl⟩
      exact g.property
    have hJ_index : J.index = J'.index * H.index := Subgroup.index_map_subtype J'
    have hKJ : K.relIndex J = (K.subgroupOf H).relIndex J' :=
      (Subgroup.relIndex_comap K H.subtype J').symm
    have hmass : J'.index * K.relIndex J ≤ 2 ^ s * K.relIndex H := by
      rw [hKJ, mul_comm]
      exact hmass0
    have hinf : (K ⊓ J).relIndex J = K.relIndex J := by
      change ((K ⊓ J).subgroupOf J).index = (K.subgroupOf J).index
      exact congrArg Subgroup.index (by ext ⟨x, hx⟩; simp [Subgroup.mem_subgroupOf])
    exact ⟨J, J'.index, hJH, hinf, ⟨hR.trans hreach0, hJ_index, hmass⟩, hwid⟩
  have hR1 : 1 ≤ R := (Nat.one_le_two_pow (n := 8 * s)).trans hR
  exact aux (chosen (π.comp H.subtype) (K.subgroupOf H) (hi.comp H.subtype_injective) hr)
    (reaches _ _ _ _) (width _ _ _ _ hR1) (mass _ _ _ _)

/-- Inductive sequence of transitive covering levels starting at root `(H₀, K₀)` with
`K₀ ≤ H₀`, subdividing while `R < K.relIndex H` (using `R₀` at a small root and `R₁ = 2^(8*s)`
below) and stopping when `K.relIndex H ≤ R`. -/
inductive CoverChain {G : Type*} [Group G] {s : ℕ}
    (π : G →* Equiv.Perm (Fin s)) (K₀ : Subgroup G) :
    Subgroup G → Subgroup G → ℕ → Type _ where
  | stop (H K : Subgroup G) (hKH : K ≤ H) (hK : K ≤ K₀) (R : ℕ) (hle : K.relIndex H ≤ R) :
      CoverChain π K₀ H K R
  | step {H K J : Subgroup G} {k : ℕ} (hKH : K ≤ H) (hK : K ≤ K₀) (R : ℕ)
      (hlt : R < K.relIndex H) (hJH : J ≤ H)
      (hcov : CoverStep s H.index (K.relIndex H) k J.index ((K ⊓ J).relIndex J))
      (hwid : k ≤ max 1 (s ^ 2) * R)
      (next : CoverChain π K₀ J (K ⊓ J) (2 ^ (8 * s))) :
      CoverChain π K₀ H K R

/-- Every level `(H', K')` along a `CoverChain` satisfies the global integer invariant
`(H'.index * K'.relIndex H')^7 * K'.relIndex H' ≤ N`. -/
def CoverChain.AllLevels {G : Type*} [Group G] {s : ℕ}
    {π : G →* Equiv.Perm (Fin s)} {K₀ H K : Subgroup G} {R : ℕ}
    (P : Subgroup G → Subgroup G → Prop) : CoverChain π K₀ H K R → Prop
  | .stop H₁ K₁ _ _ _ _ => P H₁ K₁
  | .step (H := H₁) (K := K₁) _ _ _ _ _ _ _ next => P H₁ K₁ ∧ next.AllLevels P

theorem CoverChain.invariant_all {G : Type*} [Group G] {s : ℕ}
    {π : G →* Equiv.Perm (Fin s)} {K₀ H K : Subgroup G} {R : ℕ}
    (C : CoverChain π K₀ H K R) {N : ℕ}
    (hN : (H.index * K.relIndex H) ^ 7 * K.relIndex H ≤ N) :
    C.AllLevels (fun H' K' => (H'.index * K'.relIndex H') ^ 7 * K'.relIndex H' ≤ N) := by
  induction C with
  | stop H₁ K₁ _ _ _ _ => exact hN
  | step _ _ _ _ _ hcov _ next ih =>
    exact ⟨hN, ih ((tree_invariant_step hcov).trans hN)⟩

/-- Build the complete PP 6·13 `CoverChain` by well-founded recursion on `K.relIndex H`. -/
def buildCoverChain {G : Type*} [Group G] {s : ℕ}
    (π : G →* Equiv.Perm (Fin s)) (hi : Function.Injective π)
    (hs : 1 ≤ s) (K₀ H K : Subgroup G) (hKH : K ≤ H) (hK : K ≤ K₀)
    (R : ℕ) (hR : 2 ^ (8 * s) ≤ R) : CoverChain π K₀ H K R :=
  if hle : K.relIndex H ≤ R then
    .stop H K hKH hK R hle
  else
    have hlt : R < K.relIndex H := Nat.lt_of_not_ge hle
    have hstep := crossing_cover_step π hi H K hR hlt.le
    let J : Subgroup G := Classical.choose hstep
    have hspec1 := Classical.choose_spec hstep
    let k : ℕ := Classical.choose hspec1
    have hspec := Classical.choose_spec hspec1
    have hJH : J ≤ H := hspec.1
    have hinf : (K ⊓ J).relIndex J = K.relIndex J := hspec.2.1
    have hcov : CoverStep s H.index (K.relIndex H) k J.index ((K ⊓ J).relIndex J) :=
      hinf.symm ▸ hspec.2.2.1
    have hwid : k ≤ max 1 (s ^ 2) * R := hspec.2.2.2
    have hpos : 0 < K.relIndex H := lt_of_le_of_lt (Nat.zero_le R) hlt
    have _hterm : (K ⊓ J).relIndex J < K.relIndex H := cover_step_lt hs hpos hcov
    .step hKH hK R hlt hJH hcov hwid
      (buildCoverChain π hi hs K₀ J (K ⊓ J) inf_le_right (inf_le_left.trans hK)
        (2 ^ (8 * s)) le_rfl)
termination_by K.relIndex H
decreasing_by exact _hterm

end GI.Auxiliary.SingleExponential.Components.Synchronization
