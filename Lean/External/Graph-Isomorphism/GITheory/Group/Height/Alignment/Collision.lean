module

public import GITheory.Group.Height.Alignment.Supports
public import Mathlib.GroupTheory.NoncommCoprod

@[expose] public section

/-!
# The mass loss for linked supports

Record one full coordinate for each distinct residual kernel. Their
common kernel centralizes the residual since it meets it trivially.
In each coordinate its image and the local supported alternating group
therefore embed as a direct product. This bounds the unrecorded mass
even when the original row is restricted to a smaller position orbit.
-/

namespace GI.Height.Alignment

open Function Subgroup

variable {G H T I P : Type} [Group G] [Group H] [Group T] [Group P]

theorem centralizes {W R : Subgroup G} [W.Normal] (hw : W ≤ R)
    (f : R →* H) (hi : Injective (f.comp (inclusion hw))) (x : f.ker) (w : W) :
    Commute x.val (inclusion hw w) := by
  let y := MulAut.conjNormal x.val.val w
  have he : inclusion hw y = x.val * inclusion hw w * x.val⁻¹ := rfl
  have hy : y = w := hi (by
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,he,map_mul,map_mul,map_inv,
      MonoidHom.mem_ker.mp x.property,one_mul,inv_one,mul_one])
  exact mul_inv_eq_iff_eq_mul.mp (he.symm.trans (congrArg (inclusion hw) hy))

variable [Finite T]

theorem commuting_mass (U V : Subgroup T) [IsSimpleGroup V] [Group.IsPerfect V]
    (hc : ∀ x : U, ∀ y : V, Commute x.val y.val) : mass U + mass V ≤ mass T := by
  have hd : Disjoint U V := by
    apply disjoint_def.mpr
    intro x hx hy
    have h : (⟨x,hy⟩ : V) ∈ center V :=
      mem_center_iff.mpr fun y => Subtype.ext (hc ⟨x,hx⟩ y).symm.eq
    rw [Simple.center_bot,mem_bot] at h
    exact congrArg (fun z : V => z.val) h
  let f := MonoidHom.noncommCoprod U.subtype V.subtype hc
  have hi : Injective f :=
    (MonoidHom.noncommCoprod_injective _ _ _).mpr
      ⟨U.subtype_injective,V.subtype_injective,by rwa [U.range_subtype,V.range_subtype]⟩
  rw [← mass.prod]
  exact mass.injective f hi

variable [Finite I] [Finite P] {F A : Subgroup P} [F.Normal]
    {s t : ℕ} {p : I → F →* T} {W : Subgroup A} [W.Normal]
    {e : T ≃* alternatingGroup (Fin t)} {hw : W ≤ F.comap A.subtype}
    {u : I → Finset (Fin t)} (b : Supports p e hw s u)

namespace Supports

include b

theorem invisible_mass [Finite H] (r : Proper.Row p)
    (f : F.subgroupOf A →* H)
    (hi : Injective (f.comp (inclusion (show W ≤ F.subgroupOf A from hw)))) :
    mass f.ker + Nat.card I * Alternating.massAt s ≤ Nat.card I * mass T := by
  classical
  let := Fintype.ofFinite I
  let q := fun i => (Proper.coord A (p i)).comp f.ker.subtype
  have hs := b.survives.lower
  have h5 : 5 ≤ Nat.card (Fin s) := by rw [Nat.card_fin]; omega
  have := alternatingGroup.isSimpleGroup h5
  have := GI.Alternating.perfect h5
  have hcoord (i : I) : mass (q i).range + Alternating.massAt s ≤ mass T := by
    have := (b.equiv i).isSimpleGroup
    have := Group.IsPerfect.ofSurjective (f := (b.equiv i).symm.toMonoidHom)
      (b.equiv i).symm.surjective
    rw [← Alternating.mass_eq (by omega : 5 ≤ s) (b.equiv i)]
    apply commuting_mass
    rintro ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩
    exact (centralizes _ f hi x y).map (Proper.coord A (p i))
  have hl := mass.subdirect Finset.univ q (fun x hx => Subtype.ext
    (r.separate_restricted A _ (fun i => hx i (Finset.mem_univ _))))
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Finset.card_univ,
    ← Nat.card_eq_fintype_card,smul_eq_mul,smul_eq_mul] at hu
  exact (Nat.add_le_add_right hl _).trans hu

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem linked_mass (r : Proper.Row p) (ha : Transitive A p)
    (hd : ¬ Injective fun i => (reading p hw i).ker) :
    2 * mass A + 2 * (Nat.card I * Alternating.massAt s) ≤
      Nat.card I * mass T + 2 * mass P := by
  let k := fun i => (reading p hw i).ker
  let J := Set.range k
  have : Finite J := (Set.finite_range k).to_subtype
  choose c hc using fun j : J => j.property
  let f := MonoidHom.pi fun j : J => Proper.coord A (p (c j))
  have hi : Injective (f.comp (inclusion (show W ≤ F.subgroupOf A from hw))) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro w hh
    apply mem_bot.mpr
    apply separates hw r
    intro i
    let j : J := ⟨k i,i,rfl⟩
    have hm : w ∈ k (c j) := congrFun (MonoidHom.mem_ker.mp hh) j
    rw [hc j] at hm
    exact hm
  have hk := b.invisible_mass r f hi
  have hu : 2 * mass f.range ≤ Nat.card I * mass T := by
    have h := (mass.mono f.range).trans (mass.power T J).le
    apply (Nat.mul_le_mul_left 2 h).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Proper.two_per_value k (partners r ha hd))
  have hq := mass.mono (Proper.upper A F).range
  rw [mass.kernel (Proper.upper A F),Proper.upper_ker,mass.kernel f,mass.quotient F,r.mass_power]
  omega

end Supports
end GI.Height.Alignment
