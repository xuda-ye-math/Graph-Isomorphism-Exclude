module

public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Axis

@[expose] public section

/-!
# Fixed vectors on invariant subspaces

A p-group in the defining characteristic fixes a nonzero vector on
every nonzero invariant subspace. Since the translations fix just
the first axis, any larger p-subgroup fixes that axis pointwise.
-/

namespace GI.Height.OuterBudget.Quad.Recognize

open QuadraticMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {Q : QuadraticForm F V} {A B C : Submodule F V}

variable {G : Subgroup (V ≃ₗ[F] V)} {P : Subgroup G}

theorem Stable.fixed [Finite F] [Finite V] (hs : Stable P A)
    (hp : IsPGroup (ringChar F) P) (ha : A ≠ ⊥) :
    ∃ x ∈ A, x ≠ 0 ∧ ∀ g ∈ P, g.val x = x := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let _ : MulAction P A := {
    smul := fun g v => ⟨g.val.val v.val,hs g g.property v v.property⟩
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  let _ := Fintype.ofFinite F
  let _ := Module.Finite.of_finite (R := F) (M := V)
  have hf : ringChar F ∣ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact (CharP.cast_eq_zero_iff F _ _).mp (Nat.cast_card_eq_zero F)
  have hd : ringChar F ∣ Nat.card A := by
    rw [Module.natCard_eq_pow_finrank (K := F)]
    exact hf.trans (dvd_pow_self _ (fun h => ha (Submodule.finrank_eq_zero.mp h)))
  have h0 : (0 : A) ∈ MulAction.fixedPoints P A :=
    fun g => Subtype.ext (map_zero g.val.val)
  obtain ⟨v,hv,hn⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point A hd h0
  exact ⟨v,v.property,fun he => hn (Subtype.ext he.symm),fun g hg =>
    congrArg Subtype.val (hv ⟨g,hg⟩)⟩

open GI.Orthogonal
variable {Z : Type*} [AddCommGroup Z] [Module F Z] [Finite F] [Finite Z]
    {R : QuadraticForm F Z} (hr : Regular R)

theorem axis_vector (v : Model F Z) (hv : ∀ g ∈ H hr, g.val v = v) :
    v = v.1.1 • left F Z := by
  have h (u : Z) := hv _ ((mem_H hr _).mpr ⟨u,rfl⟩)
  have ht : Nontrivial Z := Module.finrank_pos_iff.mp hr.nontrivial
  obtain ⟨u,hu⟩ := exists_ne (0 : Z)
  have he := congrArg Prod.snd (h u)
  simp only [shift_apply,move,mul_one] at he
  have hz := (smul_eq_zero.mp (add_left_cancel (he.trans (add_zero _).symm))).resolve_right hu
  have hm : v.2 = 0 := by
    apply hr.nondeg.1
    intro x
    have hh := congrArg (fun y : Model F Z => y.1.1) (h x)
    simp only [shift_apply,move,hz,zero_mul,sub_zero,one_mul] at hh
    exact sub_eq_self.mp hh
  exact Prod.ext (Prod.ext (by simp [left]) (by simp [left,hz])) (by simp [left,hm])

theorem line_of_stable {S : Subgroup (Omega R)} (hp : IsPGroup (ringChar F) S)
    (hh : H hr ≤ S) {W : Submodule F (Model F Z)} (hs : Stable S W) (hw : W ≠ ⊥) :
    left F Z ∈ W ∧ ∀ g ∈ S, g.val (left F Z) = left F Z := by
  obtain ⟨v,hv,hn,hfix⟩ := hs.fixed hp hw
  have he := axis_vector hr v (fun g hg => hfix g (hh hg))
  have hc : v.1.1 ≠ 0 := fun h => hn (he.trans (by rw [h,zero_smul]))
  refine ⟨(W.smul_mem_iff hc).mp (he ▸ hv),fun g hg => ?_⟩
  apply smul_right_injective _ hc
  dsimp only
  rw [← map_smul,← he,hfix g hg]

theorem sylow_axis {S : Subgroup (Omega R)} (hp : IsPGroup (ringChar F) S)
    (hh : H hr ≤ S) : ∀ g ∈ S, g.val (left F Z) = left F Z :=
  (line_of_stable hr hp hh (W := ⊤) (fun _ _ _ _ => Submodule.mem_top) top_ne_bot).2

end GI.Height.OuterBudget.Quad.Recognize
