module

public import GITheory.Group.Height.Outer.Geck.Positive.Root

@[expose] public section

/-!
# Simple reflections generate the Weyl group

Conjugating a reflection by any Weyl group element gives the reflection
in the image root. Induction on roots then reduces group induction to
left or right multiplication by a simple reflection.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N}

theorem ofIdx_inv (P : RootPairing ι ℤ M N) (i : ι) :
    (weylGroup.ofIdx P i)⁻¹ = weylGroup.ofIdx P i :=
  Subtype.ext (Equiv.reflection_inv P i)

theorem ofIdx_mul_self (P : RootPairing ι ℤ M N) (i : ι) :
    weylGroup.ofIdx P i * weylGroup.ofIdx P i = 1 := by
  rw [mul_eq_one_iff_inv_eq, ofIdx_inv]

theorem ofIdx_perm (P : RootPairing ι ℤ M N) (i : ι) :
    P.weylGroupToPerm (weylGroup.ofIdx P i) = P.reflectionPerm i := rfl

theorem mul_ofIdx (w : P.weylGroup) (i : ι) :
    w * weylGroup.ofIdx P i = weylGroup.ofIdx P (P.weylGroupToPerm w i) * w := by
  apply Subtype.ext
  apply Equiv.weightHom_injective P
  exact LinearEquiv.ext fun x => (w.val.weightEquiv_reflection i x)

theorem ofIdx_reflect (P : RootPairing ι ℤ M N) (i j : ι) :
    weylGroup.ofIdx P (P.reflectionPerm i j) =
      weylGroup.ofIdx P i * weylGroup.ofIdx P j * weylGroup.ofIdx P i := by
  rw [mul_ofIdx (weylGroup.ofIdx P i) j, ofIdx_perm, mul_assoc, ofIdx_mul_self, mul_one]

variable [Finite ι] [P.IsReduced]

@[elab_as_elim]
theorem weyl_induction (b : P.Base) {p : P.weylGroup → Prop} (w : P.weylGroup)
    (one : p 1) (step : ∀ (i : b.support) (w : P.weylGroup),
      p w → p (weylGroup.ofIdx P i * w)) : p w := by
  let pred : P.weylGroup → Prop := fun v => ∀ w : P.weylGroup, p w → p (v * w)
  have hmul {u v : P.weylGroup} (hu : pred u) (hv : pred v) : pred (u * v) := by
    intro x hx
    rw [mul_assoc]
    exact hu _ (hv _ hx)
  have hsimple (i : ι) (hi : i ∈ b.support) : pred (weylGroup.ofIdx P i) :=
    step ⟨i, hi⟩
  have hroot (i : ι) : pred (weylGroup.ofIdx P i) := by
    apply b.induction_reflect i (p := fun j => pred (weylGroup.ofIdx P j))
    · intro j hj
      rw [ofIdx_reflect]
      exact hmul (hmul hj hj) hj
    · exact hsimple
    · intro j k hj hk
      rw [ofIdx_reflect]
      exact hmul (hmul (hsimple k hk) hj) (hsimple k hk)
  have hall : pred w := by
    exact weylGroup.induction P (pred := fun v hv => pred ⟨v, hv⟩) hroot
      (fun x hx => by change p (1 * x); rwa [one_mul]) (fun _ _ _ _ hu hv => hmul hu hv) w.property
  simpa using hall 1 one

@[elab_as_elim]
theorem weyl_induction_right (b : P.Base) {p : P.weylGroup → Prop} (w : P.weylGroup)
    (one : p 1) (step : ∀ (i : b.support) (w : P.weylGroup),
      p w → p (w * weylGroup.ofIdx P i)) : p w := by
  have h : p (w⁻¹)⁻¹ := by
    refine weyl_induction b (p := fun v => p v⁻¹) w⁻¹ (by simpa using one) ?_
    intro i v hv
    rw [mul_inv_rev, ofIdx_inv]
    exact step i _ hv
  simpa using h

end GI.Geck.Bruhat
