module

public import GIReduce.Algebra.Finite.Cost.Action.Pair

@[expose] public section

/-!
# Action evaluation from paired generators

Refine every paired operation in the recovery dialogue. A single
source-domain sift then supplies the image matrix at an arbitrary
element of the generated subgroup.
-/

namespace GI.FiniteAlgebra.ActionProgram

open Duplex PermutationProgram Module
open Arithmetic (Square)

theorem simulate {Q T : Type*} {R : Q → Type*} {S : T → Type*} {α : Type*}
    {σ : ∀ q, R q} {τ : ∀ t, S t} (f : ∀ q, Query S (R q)) {c : ℕ}
    (hf : ∀ q, Uses τ (f q) (σ q) c) (p : Query R α) :
    Uses τ (p.substitute f) (p.run σ) ((p.requests σ).length*c) := by
  induction p with
  | done => exact Uses.ret _ _ _
  | charge _ _ ih => exact ⟨ih.run,ih.bound⟩
  | ask q k ih =>
    rw [Query.substitute,Query.run,Query.requests,List.length_cons,Nat.succ_mul,
      Nat.add_comm (_*c)]
    exact (hf q).bind (ih _)

variable {F G V X : Type*} [Field F] [DecidableEq F] [Group G] [DecidableEq G]
    [AddCommGroup V] [Module F V] {n : ℕ} [Fintype X] [DecidableEq X]
    (b : Basis (Fin n) F V) (ρ : LinearRight F G V) (π : RightAction G X)
    (xs : List X) (hf : Function.Injective π.toPerm) (hx : ∀ x, x ∈ xs) (s : List G)

def recoverMatrix (xs : List X) (pairs : List (G × (Square F n)ˣ)) (g : G) :
    Query (Refined G X F) (Square F n) :=
  ((evaluate xs pairs g).substitute resolve).bind fun z => .done z.inv

def matrixUnits (d k a n : ℕ) := recoverUnits d k a * rate n

include hf hx in
theorem recoverMatrix_spec {k a : ℕ} (hk : xs.length ≤ k) (ha : s.length ≤ a)
    (g : G) (hg : g ∈ listGroup s) :
    Uses (both π F) (recoverMatrix xs (graph s (image b ρ)) g) (matrix b ρ g)
      (matrixUnits (Fintype.card X) k a n) := by
  let z := evaluate xs (graph s (image b ρ)) g
  have hz := image_spec b ρ π xs hf hx s hk ha g hg
  have hr := simulate _ (resolve_spec π) z
  rw [show z.run _ = _ from hz.run] at hr
  refine (hr.relax (Nat.mul_le_mul_right _ hz.bound)).bind (b := 0) ?_
  exact Uses.ret _ _ _

def applyMatrix (xs : List X) (pairs : List (G × (Square F n)ˣ)) (g : G) (v : Fin n → F) :
    Query (Refined G X F) (Fin n → F) :=
  (recoverMatrix xs pairs g).bind fun M =>
    (right (Witness.checked _ (Arithmetic.vector_spec M v))).bind fun w => .done w.val

include hf hx in
theorem applyMatrix_spec {k a : ℕ} (hk : xs.length ≤ k) (ha : s.length ≤ a)
    (g : G) (hg : g ∈ listGroup s) (v : V) :
    Uses (both π F) (applyMatrix xs (graph s (image b ρ)) g (b.repr v))
      (fun i => b.repr (ρ.act g v) i) (matrixUnits (Fintype.card X) k a n + n*(n*2)) := by
  refine (recoverMatrix_spec b ρ π xs hf hx s hk ha g hg).bind ?_
  refine ((Witness.checked_spec (Arithmetic.vector_spec _ _)).right _).bind (b := 0) ?_
  refine (Uses.ret _ _ _).replace ?_
  change (matrix b ρ g).mulVec (b.repr v) = _
  rw [matrix_eq,LinearMap.toMatrix_mulVec_repr]

end GI.FiniteAlgebra.ActionProgram
