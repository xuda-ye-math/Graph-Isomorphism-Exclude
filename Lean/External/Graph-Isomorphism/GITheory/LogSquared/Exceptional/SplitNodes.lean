module

public import GITheory.LogSquared.Exceptional.Cartan
public import GITheory.Group.Height.Outer.Geck.Split

@[expose] public section

/-!
# Simple descent and adjacency for a split root datum
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

open GI.Geck RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}

theorem moves (i j : b.support) : (P.reflectionPerm j i ≠ i.val) ↔ b.cartanMatrix i j ≠ 0 := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  change P.reflectionPerm j i ≠ i.val ↔ P.pairingIn ℤ i j ≠ 0
  have he : P.pairingIn ℤ i j = P.pairing i j := P.algebraMap_pairingIn ℤ i j
  simp [ne_eq,he,P.reflectionPerm_eq_iff_smul_root,P.ne_zero]

theorem thin_equiv {G I : Type*} [Group G] (D : Datum G I) (e : b.support ≃ D.simple)
    (he : ∀ i j, Neighbour i j ↔ adjacent D (e i) (e j)) (ht : ThinBase b) :
    Thin D := by
  have hv (i : b.support) : Nat.card {j // Neighbour i j} = valency D (e i) :=
    Nat.card_congr (e.subtypeEquiv (he i))
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  have hh (j : b.support) : Nat.card {k // Neighbour j k} = Nat.card {k // Neighbour i k} ↔
      valency D (e j) = valency D (e i) := by rw [hv,hv]
  rw [← Nat.card_congr (e.subtypeEquiv hh)]
  exact ht i

variable [Fintype ι] [P.IsReduced] (K : Type*) [Field K]

theorem split_thin (h : SplitType b) : Thin (splitDatum b K) := by
  apply thin_equiv (splitDatum b K) (Equiv.refl b.support) _ (thin_split h)
  intro i j
  apply and_congr Iff.rfl
  exact (moves i j).symm.trans (not_congr (congrArg (fun f : Equiv.Perm ι => f i = i.val)
    (split_reflection b K j).symm).to_iff)

theorem split_descent (b : P.Base) : Descent (splitDatum b K) := by
  intro n hn
  exact (mem_diagonal_iff n).mpr (weyl_eq_one_of_simple_pos b hn)

end GI.LogSquared.Exceptional
end

