module

public import GIReduce.Position.Budget.Price
public import GIReduce.Position.Batches.Over

@[expose] public section

/-!
# Saving restricted answers to ambient vector questions

Only the reply type changes when the complement is projected from a
smaller group. The child retains all ambient matrices on the cyclic
space, and each target coset still requires one recursive call.
-/

namespace GI.Position.Batches.Context.Corrections

open BudgetTest GI.FiniteAlgebra.Transport WreathAction

universe u v
variable {F V C T : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] [Group T]
  {D : Context F H V C} {M Y : Subgroup H} {U : Submodule F V}
  {G X : Type v} [Group G] [DecidableEq G] [DecidableEq X]
  (E : D.Corrections M U) (w : M →* Wreath G X) (t : ℕ) (xs : List X)
  (s : List (D.batchGroup M U)) (x y : U) (hu : U = D.orbitSpan Y x.val)
  (hc : D.Commutes Y M) (ψ : T →* Y)

abbrev ArchiveOver :=
  Query.Saved (Reply := Child.Over (F := F) (V := U) ψ) (fun _ z => z.answer)
    (E.issue w x y hu hc) (jobs (D.batchMap U w) xs t s)

def gatherOver : Query (Child.Over (F := F) (V := U) ψ)
    (E.ArchiveOver w t xs s x y hu hc ψ) :=
  Query.gather _ _ _

variable (service : ∀ q : Child F Y U, q.Over ψ)

theorem gatherOver_requests :
    (E.gatherOver w t xs s x y hu hc ψ).requests service =
      (jobs (D.batchMap U w) xs t s).map (E.issue w x y hu hc) :=
  Query.gather_requests _ _ _ _

theorem archiveOver_short (a : E.ArchiveOver w t xs s x y hu hc ψ)
    (z : Record X (D.batchGroup M U) T) (hz : z ∈ a.data) : Short z.2 := by
  obtain ⟨q,hq⟩ := a.valid _ hz
  rw [← hq]
  exact q.short

variable [Finite M] [Finite X] (hx : ∀ i, i ∈ xs) (hn : xs.length = Nat.card X)
  (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t)

include hx hn hl in
theorem gatherOver_count :
    ((E.gatherOver w t xs s x y hu hc ψ).requests service).length ≤ 2^charge (Nat.card X) t := by
  let : Finite (D.batchGroup M U) := batch_finite
  rw [gatherOver_requests,List.length_map]
  exact jobs_length _ _ _ _ hx hn (fun i => (restricted_image w i).trans (hl i))

include hx hn hl in
theorem gatherOver_local (ht : 0 < t) (hd : Nat.card X ≤ t^2+t) :
    ((E.gatherOver w t xs s x y hu hc ψ).requests service).length ≤ 2^(localConstant * t^2) :=
  (E.gatherOver_count w t xs s x y hu hc ψ service hx hn hl).trans
    (Nat.pow_le_pow_right (by decide) (local_price ht hd))

include hx hn hl in
theorem gatherOver_vector (sc : Scales) (hd : Nat.card X ≤ sc.d^10) (ht : t ≤ 100000*sc.r^2) :
    ((E.gatherOver w t xs s x y hu hc ψ).requests service).length ≤ 2^(vectorConstant * sc.r^4) := by
  have hs : sc.d ≤ 2^sc.r := (Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide) _)
  exact (E.gatherOver_count w t xs s x y hu hc ψ service hx hn hl).trans
    (Nat.pow_le_pow_right (by decide) (vector_price sc.r_pos hs hd ht))

end GI.Position.Batches.Context.Corrections
