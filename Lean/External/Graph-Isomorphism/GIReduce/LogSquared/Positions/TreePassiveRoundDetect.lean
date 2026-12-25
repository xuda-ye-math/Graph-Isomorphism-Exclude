module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSmallAction

@[expose] public section

/-!
# A nontrivial perfect group is detected on an irreducible interval of its own flag
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.FiniteAlgebra Movement
variable {B E V : Type} [Group B] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E B V) (Y D : Subgroup B) {n : ℕ} (L : Flag ρ Y n)
    (silent : ∀ j : Fin n, Silent ρ D (L.term j.castSucc) (L.term j.succ))

open GI.Abelian.Types
variable [Group.IsPerfect Y] [Finite V]

theorem detect_interval (g : B) (hg : g ∈ Y) (v : V) (hv : ρ.act g v ≠ v) :
    ∃ U W : Submodule E V, ∃ step : Step ρ Y U W,
      ¬ ∀ x, Test.matrix (onStep ρ Y step) x = 1 := by
  obtain ⟨d,A,hA⟩ := exists_flag ρ Y
  by_contra hn
  have h (j : Fin d) : Silent ρ Y (A.term j.castSucc) (A.term j.succ) := by
    apply (step_ker ρ Y (hA j) le_rfl).mpr
    intro x _
    by_contra hx
    exact hn ⟨_,_,hA j,fun he => hx (he x)⟩
  have hf (i : Fin (d+1)) : spanOn ρ Y (A.term i) ≤ ⊥ := by
    induction i using Fin.induction with
    | zero => rw [A.first,span_bot]
    | succ j ih => exact (silent_step ρ Y (h j)).trans ih
  have he := hf (Fin.last d)
  rw [A.last,span_top] at he
  exact hv (sub_eq_zero.mp (show ρ.act g v - v = 0 from he (Movement.difference ρ Y hg v)))

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (q : Y →* T) [Group.IsSolvable q.ker] [Finite E]

theorem detected_action (ho : Surjective q) {r : ℕ} (hr : Nat.card V ≤ 2^r)
    (ht : r^2 < Simple.minIndex T) (g : B) (hg : g ∈ Y) (v : V) (hv : ρ.act g v ≠ v) :
    squareAction T E r := by
  obtain ⟨U,W,step,hn⟩ := detect_interval ρ Y g hg v hv
  let u := Test.matrix (onStep ρ Y step)
  obtain ⟨f,hf,hk,_⟩ := faithful_part q ho u hn
  let _ : Finite (Space U W) := Finite.of_surjective _ (U.submoduleOf W).mkQ_surjective
  let _ : FiniteDimensional E (Space U W) := Module.Finite.of_finite
  have _ : Nontrivial (Space U W) := by
    by_contra! h
    exact hn fun _ => LinearEquiv.ext fun _ => Subsingleton.elim _ _
  have _ : Group.IsPerfect u.range := Group.IsPerfect.ofSurjective
    (f := u.rangeRestrict) u.rangeRestrict_surjective
  have he : Nat.card (Space U W) ≤ 2^r :=
    (Nat.card_le_card_of_surjective _ (U.submoduleOf W).mkQ_surjective).trans
      ((Nat.card_le_card_of_injective _ W.subtype_injective).trans hr)
  exact square_from_span u.range (rank_bits E he) f hf
    (large_center f hf (Test.image_irreducible _ (simple_step ρ Y step)) he ht)

end Passive

end Mixed
end GI.LogSquared.Positions
end

