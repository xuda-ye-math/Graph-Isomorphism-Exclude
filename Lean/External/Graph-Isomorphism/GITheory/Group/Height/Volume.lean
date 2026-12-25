module

public import GITheory.Group.Height.Mass

@[expose] public section

/-!
# The uncapped additive binary length

The additive quantity here rounds each composition factor separately.
It is within a factor two of the logarithm of the order and is used for
counting the progress of central and noncentral layers.
-/

noncomputable section

namespace GI.Height

universe u

def binaryWeight : Weight.{u} ℕ where
  get S := Nat.log 2 (Nat.card S)
  congr e := by rw [Nat.card_congr e.toEquiv]

def volume (G : Type u) [Group G] [Finite G] := binaryWeight.total G

namespace volume

variable {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]

theorem congr (e : G ≃* H) : volume G = volume H := binaryWeight.total_congr e

theorem zero (G : Type u) [Group G] [Finite G] [Subsingleton G] : volume G = 0 :=
  binaryWeight.total_zero G

theorem simple (G : Type u) [Group G] [Finite G] [IsSimpleGroup G] :
    volume G = Nat.log 2 (Nat.card G) := binaryWeight.total_simple G

theorem surjection (p : G →* H) (hp : Function.Surjective p) :
    volume G = volume p.ker + volume H := binaryWeight.surjection p hp

theorem kernel (p : G →* H) : volume G = volume p.ker + volume p.range :=
  binaryWeight.kernel p

theorem quotient (N : Subgroup G) [N.Normal] : volume G = volume N + volume (G ⧸ N) :=
  binaryWeight.quotient N

theorem prod : volume (G × H) = volume G + volume H := binaryWeight.prod

theorem bounds (G : Type u) [Group G] [Finite G] :
    2 ^ volume G ≤ Nat.card G ∧ Nat.card G ≤ 2 ^ (2 * volume G) := by
  have hh : binaryWeight.Tally G (volume G) := binaryWeight.tally G
  generalize volume G = a at hh ⊢
  revert ‹Finite G›
  induction hh with
  | nil => intro _; simp [Nat.card_unique]
  | @step G H T _ _ _ _ i p hi hp he b _ ih =>
    intro _
    have : Finite H := Finite.of_injective _ hi
    have : Finite T := Finite.of_surjective _ hp
    have hu : 1 ≤ Nat.log 2 (Nat.card T) :=
      Nat.le_log_of_pow_le (by decide) (by simpa using (show 2 ≤ Nat.card T from Finite.one_lt_card))
    have hm : Nat.card T ≤ 2 ^ (2 * Nat.log 2 (Nat.card T)) :=
      (Nat.lt_pow_succ_log_self (by decide) _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.mul_add,pow_add,pow_add,Subgroup.card_eq_card_quotient_mul_card_subgroup p.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective p hp).toEquiv,
      ← he,← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv,mul_comm (Nat.card T)]
    exact ⟨Nat.mul_le_mul ih.1 (Nat.pow_log_le_self 2 Nat.card_pos.ne'),
      Nat.mul_le_mul ih.2 hm⟩

theorem le_log (G : Type u) [Group G] [Finite G] : volume G ≤ Nat.log 2 (Nat.card G) :=
  Nat.le_log_of_pow_le (by decide) (bounds G).1

theorem pos (G : Type u) [Group G] [Finite G] [Nontrivial G] : 0 < volume G := by
  by_contra! he
  have hb := (bounds G).2
  rw [Nat.eq_zero_of_le_zero he,mul_zero,pow_zero] at hb
  exact Finite.one_lt_card.not_ge hb

theorem injective {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]
    (i : H →* G) (hi : Function.Injective i) : volume H ≤ volume G := by
  rcases subsingleton_or_nontrivial G with _ | _
  · have := hi.subsingleton
    rw [zero H,zero G]
  obtain ⟨N,_,_⟩ := exists_simple_quotient G
  have hnt : N ≠ ⊤ := QuotientGroup.nontrivial_iff.mp inferInstance
  have hsmall : Nat.card N < Nat.card G := by
    simpa using Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hnt)
  let p := (QuotientGroup.mk' N).comp i
  let f : p.ker →* N := (i.comp p.ker.subtype).codRestrict N
    (fun x => (QuotientGroup.eq_one_iff (i x.val)).mp x.property)
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))
  rw [kernel p,quotient N,simple (G ⧸ N)]
  exact Nat.add_le_add (injective f hf)
    ((le_log p.range).trans (Nat.log_mono_right (Subgroup.card_le_card_group _)))
termination_by Nat.card G
decreasing_by exact hsmall

theorem mono (L : Subgroup G) : volume L ≤ volume G := injective L.subtype L.subtype_injective

theorem image (p : G →* H) (hp : Function.Surjective p) : volume H ≤ volume G :=
  (Nat.le_add_left _ _).trans (surjection p hp).ge

theorem of_section (h : IsSection G H) : volume H ≤ volume G := by
  obtain ⟨K,p,hp⟩ := h
  exact (image p hp).trans (mono K)

end volume
end GI.Height


