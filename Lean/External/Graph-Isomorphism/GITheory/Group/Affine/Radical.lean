module

public import GITheory.Group.Linear.Radical.Order
public import GITheory.Group.Linear.PrimePart.Width
public import GITheory.Group.Affine.Reduction

@[expose] public section

/-!
# Solvable kernels and mixed sections of affine primitive groups

The translation kernel adds one power of the degree to the order of
a solvable normal subgroup. Its order is a power of the defining
prime, so it adds no prime-complement factors.
-/

namespace GI

namespace Linear.PrimePart

open Subgroup

variable {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q]

omit [Finite G] [Finite Q] in
theorem kernel_dvd (σ : G →* Q) (L : Subgroup G) :
    Nat.card (σ.subgroupMap L).ker ∣ Nat.card σ.ker := by
  rw [← card_map_of_injective (K := (σ.subgroupMap L).ker) L.subtype_injective]
  apply card_dvd_of_le
  rintro _ ⟨g,hg,rfl⟩
  exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hg))

theorem Capped.extension {p n : ℕ} (h : Capped Q p n) (σ : G →* Q)
    (hk : ordCompl[p] (Nat.card σ.ker) = 1) : Capped G p n := by
  intro L
  have hd := Nat.ordCompl_dvd_ordCompl_of_dvd
    ((abelianOrder.dvd _).trans (kernel_dvd σ L)) p
  rw [hk] at hd
  rw [abelianOrder.surjection _ (σ.subgroupMap_surjective L),Nat.ordCompl_mul,
    Nat.dvd_one.mp hd,one_mul]
  exact h _

end Linear.PrimePart

namespace RightAction.Primitive

open scoped Linear
open Subgroup Linear.PrimePart

variable {G X : Type*} [Group G] [Finite G] {M : Subgroup G} [M.Normal]
    [IsMulCommutative M] {ρ : RightAction G X} (h : ρ.Primitive)
    (hf : Function.Injective ρ.toPerm) (hne : M ≠ ⊥)

include h hf hne

theorem affine_solvable (R : Subgroup G) [hr : R.Normal] [Group.IsSolvable R] :
    Nat.card R ≤ Nat.card X ^ 14 := by
  obtain ⟨p,_,V,_,_,_,σ,hk,hi,hcard,_⟩ := h.affine_image hf hne
  let f := σ.rangeRestrict
  have : (R.map f).Normal := hr.map _ σ.rangeRestrict_surjective
  have : Group.IsSolvable (R.map f) := Group.isSolvable_of_surjective (f.subgroupMap_surjective R)
  have hl := Linear.Radical.order hi.range (R.map f)
  have hd := Nat.le_of_dvd Nat.card_pos (kernel_dvd f R)
  change Nat.card _ ≤ Nat.card σ.rangeRestrict.ker at hd
  rw [MonoidHom.ker_rangeRestrict,hk,h.abelian_card hf hne] at hd
  rw [hcard] at hl
  rw [← (f.subgroupMap R).ker.card_mul_index,index_ker,
    MonoidHom.range_eq_top.mpr (f.subgroupMap_surjective R),card_top,pow_succ']
  exact Nat.mul_le_mul hd hl

theorem affine_capped :
    ∃ p : ℕ, p.Prime ∧ Capped G p (Nat.card X) := by
  obtain ⟨p,hp,V,_,_,_,σ,hk,_,hcard,_⟩ := h.affine_image hf hne
  refine ⟨p,hp.out,?_⟩
  rw [← hcard]
  apply (Capped.linear p σ.range).extension σ.rangeRestrict
  rw [MonoidHom.ker_rangeRestrict,hk,h.abelian_card hf hne,← hcard,
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := V),
    Nat.card_eq_fintype_card,ZMod.card,Nat.ordCompl_self_pow hp.out]

end RightAction.Primitive

end GI
