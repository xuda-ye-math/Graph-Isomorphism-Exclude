module

public import GIReduce.Position.Budget.Read

@[expose] public section

/-!
# Request counts and dimensions for the recursive vector dialogue
-/

namespace GI.Position.Batches.Context.Corrections

open BudgetTest GI.FiniteAlgebra.Transport WreathAction

universe u v
variable {F V C : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {M Y : Subgroup H} {U : Submodule F V}
  {G X : Type v} [Group G] [DecidableEq G] [DecidableEq X]
  (E : D.Corrections M U) (w : M →* Wreath G X) (t : ℕ) (xs : List X)
  (s : List (D.batchGroup M U)) (x y : U) (hu : U = D.orbitSpan Y x.val)
  (hc : D.Commutes Y M)

variable (service : ∀ q : Child F Y U, q.Reply)
    [Finite M] [Finite X] (hx : ∀ i, i ∈ xs) (hn : xs.length = Nat.card X)
    (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t)

include hx hn hl in
theorem prepare_count :
    ((E.prepare w t xs s x y hu hc).requests service).length ≤ 2^charge (Nat.card X) t := by
  let : Finite (D.batchGroup M U) := batch_finite
  rw [prepare_requests,List.length_map]
  exact jobs_length _ _ _ _ hx hn (fun i => (restricted_image w i).trans (hl i))

include hx hn hl in
theorem vector_count (sc : Scales) (hd : Nat.card X ≤ sc.d^10) (ht : t ≤ 100000*sc.r^2) :
    ((E.prepare w t xs s x y hu hc).requests service).length ≤ 2^(vectorConstant * sc.r^4) := by
  have hs : sc.d ≤ 2^sc.r := (Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide) _)
  exact (E.prepare_count w t xs s x y hu hc service hx hn hl).trans
    (Nat.pow_le_pow_right (by decide) (vector_price sc.r_pos hs hd ht))

include hx hn hl in
theorem local_count (ht : 0 < t) (hd : Nat.card X ≤ t^2+t) :
    ((E.prepare w t xs s x y hu hc).requests service).length ≤ 2^(localConstant * t^2) :=
  (E.prepare_count w t xs s x y hu hc service hx hn hl).trans
    (Nat.pow_le_pow_right (by decide) (local_price ht hd))

omit [Finite X] [Finite M] in
theorem child_dimension [FiniteDimensional F V] :
    Module.finrank F U ≤ Module.finrank F V :=
  Submodule.finrank_le U

end GI.Position.Batches.Context.Corrections
