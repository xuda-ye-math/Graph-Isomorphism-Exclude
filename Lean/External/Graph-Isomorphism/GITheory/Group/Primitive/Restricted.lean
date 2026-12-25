module

public import GITheory.Group.Abelian.PrimitiveOrder
public import GITheory.Group.Simple.Transitive
public import GITheory.Group.Composition

@[expose] public section

/-!
# Primitive images with restricted simple sections

For a nonabelian minimal normal subgroup, the power multiplicity is
at most log₂ of the degree, and each factor embeds into Sym(d). For
an abelian minimal normal subgroup, its order equals the degree.
The kernel of conjugation acts freely in both cases. Counting the
images of generators in the minimal normal subgroup bounds the rest.
-/

namespace GI.RightAction.Primitive

open GI.Simple

variable {G : Type} {X : Type} [Group G] [Finite G] [Finite X]
    {ρ : RightAction G X} {d n : ℕ}

/-- A uniform logarithmic budget for a single minimal normal subgroup. -/
def normBudget (d n : ℕ) := (d+2)^2 * (Nat.clog 2 n + 1)

theorem normBudget_le (d n : ℕ) : Nat.clog 2 n + 1 ≤ normBudget d n :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))

omit [Finite X] in
theorem minimal_order (hp : ρ.Primitive) (hf : Function.Injective ρ.toPerm)
    (h : GammaHat d G) (hn : Nat.card X ≤ n) {M : Subgroup G} [M.Normal]
    (hm : MinimalNormal M) :
    Nat.card M ≤ 2 ^ normBudget d n := by
  by_cases ha : IsMulCommutative M
  · rw [hp.abelian_card hf hm.nontrivial]
    exact (hn.trans (Nat.le_pow_clog (by decide : 1 < 2) n)).trans
      (Nat.pow_le_pow_right (by decide) (by have := normBudget_le d n; omega))
  obtain ⟨T,_,_,_,_,ι,_,⟨i⟩,⟨e⟩⟩ := hm.power ha
  have ht := hp.normal_transitive hf M hm.nontrivial
  have := hp.nontrivial
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hw := (transitive_product (powerAction ρ e) (power_transitive e ht)
    (power_faithful e hf) x).1
  have hwidth := (Nat.le_log_of_pow_le (by decide : 1 < 2) (hw.trans hn)).trans
    (Nat.log_le_clog 2 n)
  let t : M →* T := (Pi.evalMonoidHom _ i).comp e.toMonoidHom
  have hs : Function.Surjective t := by
    intro a
    exact ⟨e.symm (fun _ => a),by simp [t]⟩
  obtain ⟨f,hf⟩ := h.2 T ⟨M,t,hs⟩
  have hsize : Nat.card T ≤ 2^((d+2)^2) := by
    refine (Nat.card_le_card_of_injective f hf).trans ?_
    rw [Nat.card_perm,Nat.card_fin]
    refine (Nat.factorial_le_pow d).trans ?_
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := d)).le _).trans ?_
    rw [← pow_mul,← pow_two]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega) _)
  rw [Nat.card_congr e.toEquiv,Nat.card_fun,normBudget,pow_mul]
  exact (Nat.pow_le_pow_left hsize _).trans (Nat.pow_le_pow_right (by positivity) (by omega))

theorem faithful_order (hp : ρ.Primitive) (hf : Function.Injective ρ.toPerm)
    (h : GammaHat d G) (hn : Nat.card X ≤ n) :
    Nat.card G ≤ 2 ^ (2 * (normBudget d n)^2) := by
  rcases subsingleton_or_nontrivial G with hs | hg
  · rw [Nat.card_unique]
    exact Nat.one_le_pow _ _ (by decide)
  obtain ⟨M,_,_,hm⟩ := exists_minimalNormal (⊤ : Subgroup G) top_ne_bot
  have ht := hp.normal_transitive hf M hm.nontrivial
  have := hp.nontrivial
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hfree := free_centralizer hf ht x
  have hc : Nat.card (Subgroup.centralizer (M : Set G)) ≤ Nat.card X :=
    Nat.card_le_card_of_injective (fun g => ρ.act x g.val)
      (fun g k he => Subtype.ext (hfree.unique g.property k.property he))
  let f := conjugation (MulEquiv.refl M)
  have hk : f.ker = Subgroup.centralizer (M : Set G) := conjugation_kernel _
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,hk,two_mul,pow_add]
  have hm' := hp.minimal_order hf h hn hm
  have hl := (Nat.log_le_clog 2 (Nat.card M)).trans (Nat.clog_le_of_le_pow hm')
  apply Nat.mul_le_mul
  · refine (f.range.card_le_card_group.trans (automorphism_count M)).trans ?_
    rw [pow_two,pow_mul]
    exact (Nat.pow_le_pow_left hm' _).trans (Nat.pow_le_pow_right (by positivity) hl)
  · refine (hc.trans (hn.trans (Nat.le_pow_clog (by decide : 1 < 2) n))).trans ?_
    have hb := normBudget_le d n
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)

omit [Finite G] in
theorem restricted_order (hp : ρ.Primitive) (h : GammaHat d G) (hn : Nat.card X ≤ n) :
    Nat.card ρ.toPerm.range ≤ 2 ^ (2 * (normBudget d n)^2) := by
  have hg := GammaHat.of_surjective ρ.toPerm.rangeRestrict ρ.toPerm.rangeRestrict_surjective h
  have hi : Function.Injective (RightAction.ofPerm ρ.toPerm.range.subtype).toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact ρ.toPerm.range.subtype_injective
  exact hp.range.faithful_order hi hg hn

end GI.RightAction.Primitive
