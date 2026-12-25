module

public import GITheory.Group.Height.Proper.Collision

@[expose] public section

/-!
# Counting the diagonal classes

Choose one representative of each projection kernel and a distinct
partner with the same kernel. The two copies of the representative set
inject into the set of positions. The projections at the representatives
alone remain jointly injective.
-/

namespace GI.Height

theorem mass.power (T I : Type) [Group T] [Finite T] [Finite I] :
    mass (I → T) = Nat.card I * mass T := by
  let P (J : Type) : Prop := ∀ [Finite J], mass (J → T) = Nat.card J * mass T
  suffices P I from this
  apply Finite.induction_empty_option
  · intro J K e hj _
    have : Finite J := Finite.of_equiv K e.symm
    rw [← mass.congr (MulEquiv.arrowCongr e (MulEquiv.refl T)),← Nat.card_congr e]
    exact hj
  · intro _
    rw [mass.zero]
    simp
  intro J _ ih _
  let e : (Option J → T) ≃* T × (J → T) :=
    { (Equiv.piOptionEquivProd (β := fun _ : Option J => T)) with map_mul' := fun _ _ => rfl }
  have he : Nat.card (Option J) = Nat.card J + 1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Nat.card_eq_fintype_card]
  rw [mass.congr e,mass.prod,he,ih,Nat.succ_mul,add_comm]

namespace Proper

open Function

variable {I X G T : Type} [Finite I]

theorem two_per_value (f : I → X) (h : ∀ i, ∃ j, i ≠ j ∧ f i = f j) :
    2 * Nat.card (Set.range f) ≤ Nat.card I := by
  let J := Set.range f
  have : Finite J := (Set.finite_range f).to_subtype
  choose r hr using fun j : J => j.property
  choose s hs hd using fun j : J => h (r j)
  have he (j : J) : f (s j) = j.val := (hd j).symm.trans (hr j)
  have hi : Injective (Sum.elim r s : J ⊕ J → I) := by
    rintro (i|i) (j|j) hij
    · exact congrArg Sum.inl (Subtype.ext ((hr i).symm.trans
        ((congrArg f hij).trans (hr j))))
    · have eq : i = j := Subtype.ext ((hr i).symm.trans ((congrArg f hij).trans (he j)))
      subst j
      exact (hs i hij).elim
    · have eq : i = j := Subtype.ext ((he i).symm.trans ((congrArg f hij).trans (hr j)))
      subst j
      exact (hs i hij.symm).elim
    exact congrArg Sum.inr (Subtype.ext ((he i).symm.trans
      ((congrArg f hij).trans (he j))))
  have ha := Nat.card_le_card_of_injective _ hi
  rwa [Nat.card_sum,← two_mul] at ha

variable [Group G] [Finite G] [Group T] [Finite T]

theorem repeated_mass (q : I → G →* T)
    (hsep : ∀ x, (∀ i, q i x = 1) → x = 1)
    (h : ∀ i, ∃ j, i ≠ j ∧ (q i).ker = (q j).ker) :
    2 * mass G ≤ Nat.card I * mass T := by
  let k := fun i => (q i).ker
  let J := Set.range k
  have : Finite J := (Set.finite_range k).to_subtype
  choose r hr using fun j : J => j.property
  let u := MonoidHom.pi (fun j : J => q (r j))
  have hi : Injective u := by
    apply u.ker_eq_bot_iff.mp
    apply bot_unique
    intro x hx
    apply Subgroup.mem_bot.mpr
    apply hsep
    intro i
    let j : J := ⟨k i,i,rfl⟩
    have hm : x ∈ k (r j) := congrFun (MonoidHom.mem_ker.mp hx) j
    rw [hr j] at hm
    exact hm
  have hb := mass.injective u hi
  rw [mass.power] at hb
  refine (Nat.mul_le_mul_left 2 hb).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (two_per_value k h)

end Proper
end GI.Height
