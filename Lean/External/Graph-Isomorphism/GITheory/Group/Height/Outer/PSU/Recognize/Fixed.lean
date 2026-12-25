module

public import GITheory.Group.Height.Outer.PSU.Recognize.Sylow

@[expose] public section

/-!
# A defining-characteristic Sylow subgroup fixes a nonzero vector

Use the whole vector space with its zero vector. Its cardinality is
divisible by the characteristic. A p-group must therefore fix at
least one further vector.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

namespace Recognize

omit [StarRing F] [Fintype ι] in
theorem vector_card [Finite F] : ringChar F ∣ Nat.card (V ι F) := by
  let _ := Fintype.ofFinite F
  have hf : ringChar F ∣ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact (CharP.cast_eq_zero_iff F _ _).mp (Nat.cast_card_eq_zero F)
  rw [V,Nat.card_prod]
  exact dvd_mul_of_dvd_left hf _

theorem fixed [Finite F] (S : Subgroup (SU ι F)) (hS : IsPGroup (ringChar F) S) :
    ∃ v : V ι F, v ≠ 0 ∧ ∀ g ∈ S, g.val v = v := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let _ : MulAction S (V ι F) := {
    smul := fun g v => g.val.val v
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  have h0 : (0 : V ι F) ∈ MulAction.fixedPoints S (V ι F) :=
    fun g => map_zero g.val.val
  obtain ⟨v,hv,hn⟩ := hS.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (V ι F) vector_card h0
  exact ⟨v,hn.symm,fun g hg => hv ⟨g,hg⟩⟩

end Recognize
end GI.Height.OuterBudget.Unitary
