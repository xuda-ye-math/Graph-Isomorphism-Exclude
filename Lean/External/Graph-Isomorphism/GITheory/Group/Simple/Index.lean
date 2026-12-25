module

public import GITheory.Group.Simple.Split

@[expose] public section

/-!
# Counting coordinate images with repeated kernels

Delete all coordinates with the same kernel at once. A proper image
pays for at least one removed coordinate. A full image pays for at
least two because it has a partner with the same kernel. The order
bound is formulated for arbitrary powers so it covers both point
stabilizer estimates without fractional exponents.
-/

namespace GI.Simple

variable {G T ι : Type*} [Group G] [Group T]

def jointKernel (p : ι → G →* T) (s : Finset ι) : Subgroup G :=
  ⨅ i ∈ (s : Set ι), (p i).ker

@[simp] theorem mem_jointKernel (p : ι → G →* T) (s : Finset ι) (x : G) :
    x ∈ jointKernel p s ↔ ∀ i ∈ s, p i x = 1 := by
  simp [jointKernel, Subgroup.mem_iInf, MonoidHom.mem_ker]

/-- Passing to the kernel of a projection costs at most the size of
its range, even inside an arbitrary subgroup. -/
theorem restrict_card [Finite G] (p : G →* T) (K L : Subgroup G)
    (hk : K ⊓ p.ker ≤ L) : Nat.card K ≤ Nat.card L * Nat.card p.range := by
  let q := p.comp K.subtype
  have hker : Nat.card q.ker ≤ Nat.card L := by
    let f : q.ker → L := fun x => ⟨x.val.val, hk ⟨x.val.property, x.property⟩⟩
    exact Nat.card_le_card_of_injective f
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : L => (z : G)) h)))
  have hrange : q.range ≤ p.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩
  have : Finite p.range := Finite.of_surjective _ p.rangeRestrict_surjective
  rw [← q.ker.card_mul_index, Subgroup.index_ker]
  exact Nat.mul_le_mul hker (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hrange))

private theorem extend_bound {a M k w v : ℕ} (ha : a ≤ M) (hw : k ≤ w)
    (h : v * a ^ k ≤ M ^ k) : v * a ^ w ≤ M ^ w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [pow_add, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left ha _)

def Partners (p : ι → G →* T) (s : Finset ι) : Prop :=
  ∀ i ∈ s, Function.Surjective (p i) → ∃ j ∈ s, j ≠ i ∧ (p j).ker = (p i).ker

theorem count_coordinates [Finite G] (p : ι → G →* T) (s : Finset ι) (hp : Partners p s)
    (a M k : ℕ) (ha : a ≤ M)
    (hproper : ∀ i, ¬ Function.Surjective (p i) → Nat.card (p i).range ^ k * a ≤ M)
    (hfull : ∀ i, Function.Surjective (p i) → Nat.card (p i).range ^ k * a ^ 2 ≤ M ^ 2) :
    Nat.card G ^ k * a ^ s.card ≤ Nat.card (jointKernel p s) ^ k * M ^ s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s = ∅
    · simp [he, jointKernel]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    let b := s.filter fun j => (p j).ker = (p i).ker
    let t := s \ b
    have hbi : i ∈ b := Finset.mem_filter.mpr ⟨hi, rfl⟩
    have hbs : b ⊆ s := Finset.filter_subset _ _
    have htl : t ⊂ s := Finset.sdiff_ssubset hbs ⟨i, hbi⟩
    have hcard : t.card + b.card = s.card := Finset.card_sdiff_add_card_eq_card hbs
    have hpt : Partners p t := by
      intro j hj hfull'
      obtain ⟨hjs, hjb⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨l, hl, hne, heq⟩ := hp j hjs hfull'
      refine ⟨l, Finset.mem_sdiff.mpr ⟨hl, ?_⟩, hne, heq⟩
      intro hlb
      exact hjb (Finset.mem_filter.mpr ⟨hjs, heq.symm.trans (Finset.mem_filter.mp hlb).2⟩)
    have hstep : Nat.card (jointKernel p t) ≤
        Nat.card (jointKernel p s) * Nat.card (p i).range := by
      apply restrict_card (p i)
      intro x hx
      apply (mem_jointKernel p s x).mpr
      intro j hj
      by_cases hjb : j ∈ b
      · apply MonoidHom.mem_ker.mp
        rw [(Finset.mem_filter.mp hjb).2]
        exact hx.2
      · exact (mem_jointKernel p t x).mp hx.1 j (Finset.mem_sdiff.mpr ⟨hj, hjb⟩)
    have hblock : Nat.card (p i).range ^ k * a ^ b.card ≤ M ^ b.card := by
      by_cases hf : Function.Surjective (p i)
      · obtain ⟨j, hj, hne, heq⟩ := hp i hi hf
        have h2 : 1 < b.card := Finset.one_lt_card.mpr
          ⟨j, Finset.mem_filter.mpr ⟨hj, heq⟩, i, hbi, hne⟩
        exact extend_bound ha h2 (hfull i hf)
      · have h1 : 1 ≤ b.card := Finset.card_pos.mpr ⟨i, hbi⟩
        exact extend_bound ha h1 (by simpa using hproper i hf)
    rw [← hcard, pow_add, pow_add, ← mul_assoc]
    calc
      _ ≤ Nat.card (jointKernel p t) ^ k * M ^ t.card * a ^ b.card :=
        Nat.mul_le_mul_right _ (ih t htl hpt)
      _ ≤ (Nat.card (jointKernel p s) * Nat.card (p i).range) ^ k * M ^ t.card * a ^ b.card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hstep k))
      _ = Nat.card (jointKernel p s) ^ k * M ^ t.card *
          (Nat.card (p i).range ^ k * a ^ b.card) := by
        rw [mul_pow, mul_right_comm _ _ (M ^ t.card), mul_assoc]
      _ ≤ _ := by rw [← mul_assoc _ (M ^ t.card) (M ^ b.card)]; exact Nat.mul_le_mul_left _ hblock

end GI.Simple
