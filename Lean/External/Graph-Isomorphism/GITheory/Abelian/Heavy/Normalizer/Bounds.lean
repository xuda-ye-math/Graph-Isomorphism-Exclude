module

public import GITheory.Abelian.Heavy.Normalizer.Faithful
public import GITheory.Abelian.Heavy.Bounds

@[expose] public section

/-!
# The normalizer and dual dimension estimates

For an irreducible faithful action with at most 2^w vectors, the
relevant induced action costs at most (290+4c)w. Here c is an exponent
for outer orders of finite nonabelian simple groups as a function of
permutation degree.
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.Height GI.Linear Subgroup

variable {K : Type} [Group K] [Finite K]

theorem mass_quotient_sup (A B : Subgroup K) [A.Normal] [B.Normal] :
    mass (K ⧸ A) ≤ mass B + mass (K ⧸ (A ⊔ B : Subgroup K)) := by
  let q := QuotientGroup.mk' A
  have : ((A ⊔ B).map q).Normal :=
    (show (A ⊔ B).Normal from inferInstance).map _ (QuotientGroup.mk'_surjective A)
  have he : (A ⊔ B).map q = B.map q := by
    have ha : A.map q = ⊥ := (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' A).ge
    rw [Subgroup.map_sup,ha,bot_sup_eq]
  rw [mass.quotient ((A ⊔ B).map q),mass.congr
    (QuotientGroup.quotientQuotientEquivQuotient A (A ⊔ B) le_sup_left),he]
  exact Nat.add_le_add_right (mass.image _ (q.subgroupMap_surjective B)) _

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {σ : K →* (V ≃ₗ[F] V)} {c w : ℕ}

theorem bounds (bound : Simple.OuterOrder.{0} c) (hf : Function.Injective σ)
    (hi : Irreducible σ) (hw : Nat.card V ≤ 2^w) :
    Bounds K (Nat.card V) ((290+4*c)*w) := by
  have hl := (Nat.log_mono_right hw).trans (Nat.log_pow (by decide : 1 < 2) _).le
  have he : (290+4*c)*w = w+(289+4*c)*w := by
    rw [show 290+4*c = 1+(289+4*c) by omega,add_mul,one_mul]
  constructor
  · intro N hn hs
    apply (mass_quotient_sup (centralizer (N : Set K)) N).trans
    rw [mass.congr (QuotientGroup.quotientMulEquivOfEq (sup_comm _ _)),he]
    exact Nat.add_le_add ((mass.le_log _).trans ((Nat.log_mono_right hs).trans hl))
      (faithful_outer bound hf hi hw N)
  · intro N hn hs
    apply (mass_quotient_sup N (centralizer (N : Set K))).trans
    rw [he]
    have hc := (faithful_dual hf hi N hs).le
    exact Nat.add_le_add ((mass.le_log _).trans ((Nat.log_mono_right hc).trans hl))
      (faithful_outer bound hf hi hw N)
  · exact (faithful_abelian bound hf hi hw).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))

theorem bounds_clog (bound : Simple.OuterOrder.{0} c) (hf : Function.Injective σ)
    (hi : Irreducible σ) :
    Bounds K (Nat.card V) ((290+4*c)*Nat.clog 2 (Nat.card V)) :=
  bounds bound hf hi (Nat.le_pow_clog (by decide : 1 < 2) _)

end GI.Abelian.Heavy.Normalizer
