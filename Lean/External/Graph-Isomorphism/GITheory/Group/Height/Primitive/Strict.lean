module

public import GITheory.Group.Height.Primitive.Factor

@[expose] public section

/-!
# Primitive images other than the full alternating action
-/

namespace GI.Height

open GI.Simple Equiv

variable {X : Type} [Fintype X] [DecidableEq X] {t : ℕ}

theorem primitive_alt_of_estimates
    (main : CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt CFSG.Scale.floor)
    (ht : 5 ≤ t) (h : ¬ Alternating.TypeI t)
    (D : Subgroup (Perm X)) (hp : (RightAction.ofPerm D.subtype).Primitive)
    (hn : ¬ alternatingGroup X ≤ D) (hs : Nat.card X ≤ t) :
    height D + 3 ≤ Alternating.price t := by
  rcases subsingleton_or_nontrivial D with _|_
  · apply Primitive.margin ht h hs
    exact le_trans (height.le_iff.mpr ((At.zero D).mpr inferInstance)) (Nat.zero_le _)
  let ρ := RightAction.ofPerm D.subtype
  have hf : Function.Injective ρ.toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact D.subtype_injective
  obtain ⟨M,_,_,hm⟩ := exists_minimalNormal (⊤ : Subgroup D) top_ne_bot
  have hM := hp.normal_transitive hf M hm.nontrivial
  have := hp.nontrivial
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  by_cases ha : IsMulCommutative M
  · have hv := Primitive.transitive_small hf hM x (hp.abelian_card hf hm.nontrivial).le
    apply Primitive.margin ht h hs
    refine (height.le_iff.mpr (coarse_bound estimates D)).trans
      ((Primitive.coarse_size D hv).trans ?_)
    omega
  obtain ⟨T,_,_,_,_,I,_,_,⟨f⟩⟩ := hm.power ha
  let i := Classical.arbitrary I
  let p : M →* T := (Pi.evalMonoidHom _ i).comp f.toMonoidHom
  have hsur : Function.Surjective p := fun a =>
    ⟨f.symm (fun _ => a),by simp [p]⟩
  have hd : EmbedsSym (Nat.card X) T :=
    (IsSection.of_maps (D.subtype.comp M.subtype)
      (D.subtype_injective.comp M.subtype_injective) p hsur).embedsSym_perm (le_refl _)
  have ht' := power_transitive f hM
  have hf' := power_faithful f hf
  let τ := powerAction ρ f
  have hw := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (transitive_product τ ht' hf' x).1
  have ha' : 5 ≤ letters T → letters T ^ 4 ≤ 2^40 * Nat.card X ^3 := by
    intro hv
    obtain ⟨_,⟨e⟩⟩ := letters_mem hv
    apply Primitive.power_gap hv e τ ht' hf' _ x
    intro hl
    apply hn
    apply le_trans hl
    rintro _ ⟨a,rfl⟩
    have he' : τ.toPerm a = ρ.toPerm (f.symm a).val := by
      ext z
      simp [RightAction.toPerm_apply,τ,powerAction]
    rw [he',RightAction.toPerm_ofPerm]
    exact (f.symm a).val.property
  obtain ⟨e,he,hc⟩ := Primitive.factor_cost main estimates ht h hs hd ha' hw
  exact (Nat.add_le_add_right (height.le_iff.mpr
    (Primitive.transitive_power hf hM x f he)) _).trans hc

theorem primitive_alt
    (main : CFSG.Factors) (outer : OuterSolvable.{0})
    (ht : 5 ≤ t) (h : ¬ Alternating.TypeI t)
    (D : Subgroup (Perm X)) (hp : (RightAction.ofPerm D.subtype).Primitive)
    (hn : ¬ alternatingGroup X ≤ D) (hs : Nat.card X ≤ t) :
    height D + 3 ≤ Alternating.price t :=
  primitive_alt_of_estimates main (OuterBudget.Estimates.of_solvable outer).at_floor ht h D hp hn hs

end GI.Height


