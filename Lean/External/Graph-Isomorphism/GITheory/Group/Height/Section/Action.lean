module

public import GITheory.Group.Height.Section.Letters
public import GITheory.Group.Height.Nonalternating

@[expose] public section

/-!
# Detection by a single old simple action

All the low-height decisions refer only to the subgroup acting on
one old simple quotient. If it contains every inner action, normality
forces surjectivity. Otherwise the price obstruction leaves only the
type-II alternating case.
-/

namespace GI.Height

open Simple Subgroup Function

variable {G T : Type} [Group G] [Finite G] [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] {D : Subgroup G} [D.Normal] {j : ℕ}

theorem proper_inner (hi : TypeI T) (U : Subgroup (MulAut T))
    (hu : U ≤ inner T) (hm : ¬ inner T ≤ U) :
    height U < price T := by
  have he := mass.strict (U.subgroupOf (inner T)) (mt subgroupOf_eq_top.mp hm)
  rw [mass.congr (subgroupOfEquivOfLe hu),
    ← mass.congr (show T ≃* inner T from MonoidHom.ofInjective conj_injective)] at he
  rw [price_eq hi]
  exact (height.mass_bound U).trans_lt (Nat.mul_lt_mul_of_pos_left he (by decide))

theorem separate_action
    (main : CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
    (ht : price T ≤ j+1) (ha : At (j+1-price T) (G ⧸ D))
    (hw : residual j G ≤ D)
    (f : D →* MulAut T) (p : residual j G →* T)
    (hi : TypeI T → f.range ≤ inner T)
    (hf : ∀ d : D, ∀ w : residual j G, f d (p w) = p (MulAut.conjNormal d.val w))
    (hc : ∀ w : residual j G, f (inclusion hw w) = MulAut.conj (p w))
    (x : residual j G) (hx : p x ≠ 1) : Separated (j+1) x := by
  by_cases hh : inner T ≤ f.range
  · refine ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,p,
      inner_surjective f p hf hh x hx,⟨ht,D,inferInstance,ha,?_⟩,hx⟩
    intro d hd
    let a : D := ⟨d,hd⟩
    constructor
    · intro w hw'
      rw [← hf a,hw',map_one]
    intro h
    obtain ⟨t,hg⟩ := hi h (show f a ∈ f.range from ⟨a,rfl⟩)
    exact ⟨t,fun w => by rw [← hf a,← hg,MulAut.conj_apply]⟩
  have hx' : f (inclusion hw x) ≠ 1 := by
    rw [hc]
    exact fun h => hx (conj_injective (h.trans (map_one _).symm))
  have hb := residual.obstruction ht ha hw f x hx'
  have ho : ¬ TypeI T := fun h => hb.not_gt (proper_inner h _ (hi h) hh)
  have hv : 5 ≤ letters T := by
    by_contra hl
    exact hb.not_gt (proper_nonalt_of_estimates main estimates hl ho _ hh)
  obtain ⟨_,⟨e⟩⟩ := letters_mem hv
  have hn := mt (typeI_alt hv e).mpr ho
  have hl := Alternating.large hv hn
  let σ := MulEquiv.ofBijective _ (GI.Alternating.conjugation_bijective
    (show 7 ≤ Nat.card (Fin (letters T)) by rw [Nat.card_fin]; omega))
  let r := (MulAut.congr e).trans σ.symm
  rw [price_alt hv e] at ht ha
  apply separate_letters main estimates hv hn ht ha hw (r.toMonoidHom.comp f)
    (Nat.card_fin _).le x
  exact fun he => hx' (r.injective (he.trans (map_one r).symm))

end GI.Height

