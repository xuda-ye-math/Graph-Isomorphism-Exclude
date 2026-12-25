module

public import GITheory.LogSquared.Positions.ConstituentLift

@[expose] public section

/-!
# A smaller irreducible matrix group or irreducibility on the normal subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

def Smaller (E T : Type) [Field E] [Group T] (n d : ℕ) : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Module E W] [Finite W], Nat.card W < d →
    ∀ L : Subgroup (W ≃ₗ[E] W), Linear.Irreducible L.subtype →
    ∀ q : L →* T, Function.Surjective q → Sees q n

variable [Finite V] (p : J →* T)

/-- Every normal subgroup with invisible centralizer acts irreducibly in
a smallest counterexample. -/
theorem normal_irreducible (hj : Linear.Primitive J) (hn : 1 ≤ n)
    (ih : Smaller E T n (Nat.card V)) (hf : ¬ Sees p n)
    (N : Subgroup J) [N.Normal] (hc : Subgroup.centralizer (N : Set J) ≤ p.ker) :
    Linear.Irreducible (J.subtype.comp N.subtype) := by
  refine ⟨hj.1.nontrivial,?_⟩
  intro U hu
  by_cases he : U = ⊥
  · exact Or.inl he
  right
  by_contra ht
  obtain ⟨W,hw,h⟩ := constituent_below N U (fun a ha => hu ⟨a,ha⟩) he
  apply hf
  apply h.restrict p hj hc hn
  apply ih _ _ h.irreducible.range
  have hne : W ≠ ⊤ := fun e => ht (top_unique (e.symm.le.trans hw))
  obtain ⟨x,hx⟩ := SetLike.exists_notMem_of_ne_top W hne
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt hx

end Test

end GI.LogSquared.Positions
end

