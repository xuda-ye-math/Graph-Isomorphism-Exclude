module

public import GITheory.LogSquared.Classical.Evaluate

@[expose] public section

/-!
# The evaluation isomorphism

Rank-one maps read each contraction of a tensor from its evaluation.
In particular, the dimension bound counts every copy, including when
a later quotient of the multiplicity space is not a direct summand.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct

variable {U Z K V W : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (D : Data U Z K) (A : U → (V ≃ₗ[K] V)) (B : U → (W ≃ₗ[K] W))

omit [AddCommGroup U] in
theorem read_coordinate (f : Dual K V) (x : V) (S : End K W)
    (hs : Extends A B (f.smulRight x) S) (u : V ⊗[K] (copies A B)) :
    (contract A B f u).val x = S (evaluate A B u) := by
  induction u with
  | tmul v T =>
    rw [evaluate_pure,contract_pure,hs _ T.property,LinearMap.smulRight_apply,map_smul]
    rfl
  | add u v hu hv =>
    rw [map_add,map_add,map_add,← hu,← hv]
    rfl

variable [IsAlgClosed K] [Fintype U] [FiniteDimensional K V] [Nontrivial V]
    (ha : D.Acts A) (hs : Simple A) (hc : (Fintype.card U : K) ≠ 0)

include ha hs hc

theorem evaluation_injective : Function.Injective (evaluate A B) := by
  intro u v h
  have e (f : Dual K V) : contract A B f u = contract A B f v := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨S,hS⟩ := D.extension A B ha hs hc (f.smulRight x)
    rw [read_coordinate A B f x S hS,read_coordinate A B f x S hS,h]
  let b := Module.finBasis K V
  rw [← recover_tensor A B b u,← recover_tensor A B b v]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun T => b i ⊗ₜ[K] T) (e _)

noncomputable def evaluation (hb : D.Acts B) :
    V ⊗[K] (copies A B) ≃ₗ[K] W :=
  LinearEquiv.ofBijective (evaluate A B)
    ⟨D.evaluation_injective A B ha hs hc,D.evaluation_onto A B ha hb hc⟩

theorem multiplicity (hb : D.Acts B) :
    finrank K V * finrank K (copies A B) = finrank K W := by
  have e := (D.evaluation A B ha hs hc hb).finrank_eq
  rwa [Module.finrank_tensorProduct] at e

end GI.LogSquared.Classical.Twist.Data
