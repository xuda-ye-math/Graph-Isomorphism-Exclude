module

public import GITheory.Group.Height.Permutation

@[expose] public section

/-!
# Strict subgroup monotonicity and arbitrary sections

A proper subgroup has at least a unit logarithmic saving. When a
simple factor uses the alternate cap, the previous permutation
estimate supplies the same strict saving there. An injection into an
arbitrary finite group can then be checked one simple quotient at a
time, retaining equality of orders when the masses coincide.
-/

namespace GI.Height.mass

universe u

variable {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]

theorem proper_simple [IsSimpleGroup G] (L : Subgroup G) (h : L ≠ ⊤) :
    mass L < mass G := by
  rw [simple G]
  rcases basic_cases G with he|⟨n,hn,⟨e⟩,he⟩
  · rw [he]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    rw [pow_succ',← L.index_mul_card]
    exact Nat.mul_le_mul (Subgroup.one_lt_index_of_ne_top h) (two_pow _)
  let X := ULift.{u} (Fin n)
  let w : G ≃* alternatingGroup X := e.trans (Equiv.ulift.symm.altCongrHom)
  let f : L →* Equiv.Perm X :=
    (alternatingGroup X).subtype.comp (w.toMonoidHom.comp L.subtype)
  have hi : Function.Injective f :=
    (alternatingGroup X).subtype_injective.comp (w.injective.comp L.subtype_injective)
  have ha : ¬ alternatingGroup X ≤ f.range := by
    intro hle
    apply h
    apply top_unique
    intro g _
    obtain ⟨y,hy⟩ := hle (w g).property
    exact (w.injective (show w y.val = w g from Subtype.ext hy)) ▸ y.property
  have hc : Nat.card X = n := (Nat.card_congr Equiv.ulift).trans (Nat.card_fin n)
  have hm := missing f.range (by omega) ha
  rw [hc] at hm
  rw [subgroup f hi,he]
  unfold altCost
  omega

theorem simple_bound [IsSimpleGroup G] (L : Subgroup G) :
    mass L ≤ mass G ∧ (mass L = mass G → L = ⊤) := by
  by_cases he : L = ⊤
  · exact ⟨he.symm ▸ (congr (Subgroup.topEquiv (G := G))).le,fun _ => he⟩
  have h := proper_simple L he
  exact ⟨h.le,fun e => (h.ne e).elim⟩

theorem injective_order {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]
    (i : H →* G) (hi : Function.Injective i) :
    mass H ≤ mass G ∧ (mass H = mass G → Nat.card H = Nat.card G) := by
  rcases subsingleton_or_nontrivial G with ht|hn
  · have := hi.subsingleton
    rw [zero H,zero G,Nat.card_unique,Nat.card_unique]
    simp
  obtain ⟨N,_,_⟩ := exists_simple_quotient G
  have hnt : N ≠ ⊤ := QuotientGroup.nontrivial_iff.mp inferInstance
  have hsmall : Nat.card N < Nat.card G := by
    simpa using Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hnt)
  let p := (QuotientGroup.mk' N).comp i
  let f : p.ker →* N := (i.comp p.ker.subtype).codRestrict N
    (fun x => (QuotientGroup.eq_one_iff (i x.val)).mp x.property)
  have hf : Function.Injective f := fun _ _ he =>
    Subtype.ext (hi (congrArg (fun z : N => z.val) he))
  obtain ⟨hk,hke⟩ := injective_order f hf
  obtain ⟨hr,hre⟩ := simple_bound p.range
  rw [kernel p,quotient N]
  refine ⟨Nat.add_le_add hk hr,fun h => ?_⟩
  have he := hke (by omega)
  have ht := hre (by omega)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup p.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange p).toEquiv,ht,Subgroup.card_top,
    he,← Subgroup.card_eq_card_quotient_mul_card_subgroup N]
termination_by Nat.card G
decreasing_by exact hsmall

theorem injective (i : H →* G) (hi : Function.Injective i) : mass H ≤ mass G :=
  (injective_order i hi).1

theorem mono (L : Subgroup G) : mass L ≤ mass G :=
  injective L.subtype L.subtype_injective

theorem strict (L : Subgroup G) (h : L ≠ ⊤) : mass L < mass G :=
  lt_of_le_of_ne (mono L) (fun he =>
    h (L.eq_top_of_card_eq ((injective_order L.subtype L.subtype_injective).2 he)))

theorem of_section (h : IsSection G H) : mass H ≤ mass G := by
  obtain ⟨K,p,hp⟩ := h
  exact (image p hp).trans (mono K)

end GI.Height.mass
