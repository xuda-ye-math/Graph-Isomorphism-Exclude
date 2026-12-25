module

public import GITheory.LogSquared.Models.Shears

@[expose] public section

/-!
# Two uniform size bounds from one paired linear subgroup
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

/-- The first inequality pays for all square matrices, the second for vectors.
The presentation is chosen before the degree of a faithful action. -/
structure Sizes (T F : Type) [Group T] (m : ℕ) : Prop where
  dimension : 20 ≤ m
  matrices : Nat.card F ^ (m*m) ≤ Nat.card T ^ 64
  vectors : ∀ {d : ℕ}, EmbedsSym d T → Nat.card F ^ m ≤ d ^ 16

variable {G : Type} [Group G] {k m : ℕ}

theorem pull_center (f : G →* T) (hf : f.ker ≤ Subgroup.center G)
    {H : Type} [Group H] (u : H →* G) (hu : Function.Injective u) :
    (f.comp u).ker ≤ Subgroup.center H := by
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply hu
  rw [map_mul, map_mul]
  exact Subgroup.mem_center_iff.mp (hf (show u x ∈ f.ker from hx)) _

theorem quotient (e : (G ⧸ Subgroup.center G) ≃* T) :
    ∃ p : G →* T, Function.Surjective p ∧ p.ker = Subgroup.center G := by
  let f := QuotientGroup.mk' (Subgroup.center G)
  refine ⟨e.toMonoidHom.comp f, e.surjective.comp (QuotientGroup.mk'_surjective _), ?_⟩
  ext g
  change e (f g) = 1 ↔ _
  rw [← map_one e, e.injective.eq_iff]
  exact QuotientGroup.eq_one_iff g

theorem double_degree [Nontrivial T] [Finite T] {d : ℕ} (hd : EmbedsSym d T) :
    2*d ≤ d^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hd.two_le

theorem from_block [Finite T] [Nontrivial T] [Finite F]
    (hm : 20 ≤ m) (hmk : m ≤ 8*k)
    (p : SpecialLinearGroup (Pair k) F →* T) (hp : p.ker ≤ Subgroup.center _) :
    Sizes T F m := by
  have : NeZero k := ⟨by omega⟩
  refine ⟨hm, ?_, ?_⟩
  · have hw : m*m ≤ (k*k)*64 :=
      (Nat.mul_le_mul hmk hmk).trans_eq (by ring)
    exact (Nat.pow_le_pow_right Nat.card_pos hw).trans
      ((pow_mul _ _ _).le.trans (Nat.pow_le_pow_left (shear_order p hp) _))
  · intro d hd
    obtain ⟨E, _, _, f, hf, he⟩ := extension F k
    have h := (hd.field_size (LinearRoot.central f hf p hp) (by decide)).trans
      (double_degree hd)
    rw [he] at h
    refine (Nat.pow_le_pow_right Nat.card_pos hmk).trans ?_
    rw [Nat.mul_comm 8, pow_mul]
    exact (Nat.pow_le_pow_left h 8).trans_eq (by rw [← pow_mul])

end GI.LogSquared.Models

