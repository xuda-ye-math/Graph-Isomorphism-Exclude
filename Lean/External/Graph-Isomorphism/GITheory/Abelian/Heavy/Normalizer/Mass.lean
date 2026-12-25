module

public import GITheory.Abelian.Heavy.Normalizer.Subdirect
public import GITheory.Group.Height.Components

@[expose] public section

/-!
# Paying for the action modulo inner automorphisms

Three terms suffice. We charge the top permutation image by mass,
the local outer images by order and the remaining solvable subnormal
section by the abelian composition factor product.
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.Height Subgroup

variable {G A B : Type} [Group G] [Group A] [Group B] [Finite G] [Finite A] [Finite B]

theorem mass_kernel_inf (q : G →* A) (P : Subgroup G) :
    mass P = mass (q.ker ⊓ P : Subgroup G) + mass (q.comp P.subtype).range := by
  have he := mass.kernel (q.comp P.subtype)
  have h : (q.comp P.subtype).ker = q.ker.subgroupOf P := rfl
  rwa [h,mass.congr ((q.ker.subgroupOf P).equivMapOfInjective P.subtype
    P.subtype_injective),subgroupOf_map_subtype] at he

theorem mass_restrict (q : G →* A) (p : G →* B) :
    mass q.range ≤ mass (q.comp p.ker.subtype).range + mass p.range := by
  have h₁ := mass_kernel_inf q p.ker
  have h₂ := mass_kernel_inf p q.ker
  rw [inf_comm] at h₂
  have := mass.kernel p
  have := mass.kernel q
  omega

theorem mass_factors (q : G →* A) (hq : Function.Surjective q)
    (p : G →* B) {Y : Type} [Group Y] [Finite Y] (r : p.ker →* Y)
    (hs : Group.IsSolvable ((q.comp p.ker.subtype).comp r.ker.subtype).range) :
    mass A ≤ Nat.log 2 (abelianOrder G) + Nat.log 2 (Nat.card Y) + mass p.range := by
  let z := (q.comp p.ker.subtype).comp r.ker.subtype
  have hb : Nat.card z.range ≤ abelianOrder G := by
    rw [← abelianOrder.of_solvable]
    have he := abelianOrder.kernel z
    exact ((Nat.le_mul_of_pos_left _ (abelianOrder.pos z.ker)).trans he.ge).trans
      ((abelianOrder.normal r.ker).trans (abelianOrder.normal p.ker))
  have h₁ := mass_restrict q p
  rw [MonoidHom.range_eq_top.mpr hq,mass.congr topEquiv] at h₁
  exact h₁.trans (Nat.add_le_add_right ((mass_restrict _ r).trans
    (Nat.add_le_add ((mass.le_log _).trans (Nat.log_mono_right hb))
      ((mass.le_log _).trans (Nat.log_mono_right r.range.card_le_card_group)))) _)

variable {ι : Type} [Fintype ι] {H : ι → Type} [∀ i, Group (H i)] [∀ i, Finite (H i)]

theorem mass_subdirect (N : Subgroup G) [N.Normal] (p : G →* B)
    (f : ∀ i, p.ker →* H i) (hsep : ∀ x, (∀ i, f i x = 1) → x = 1)
    [hD : ∀ i, ((N.subgroupOf p.ker).map (f i)).Normal] :
    mass (G ⧸ envelope N) ≤ Nat.log 2 (abelianOrder G) +
      Nat.log 2 (∏ i, Nat.card (H i ⧸ envelope ((N.subgroupOf p.ker).map (f i)))) +
      mass p.range := by
  let D := fun i => (N.subgroupOf p.ker).map (f i)
  let Y := fun i => H i ⧸ envelope (D i)
  let r : p.ker →* (∀ i, Y i) :=
    MonoidHom.pi fun i => (QuotientGroup.mk' (envelope (D i))).comp (f i)
  rw [← Nat.card_pi]
  apply mass_factors _ (QuotientGroup.mk'_surjective (envelope N)) p r
  apply solvable_kernel f hsep hD
  intro x hx i
  exact (QuotientGroup.eq_one_iff _).mp (congrFun (MonoidHom.mem_ker.mp hx) i)

end GI.Abelian.Heavy.Normalizer
