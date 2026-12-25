module

public import GIReduce.Position.Budget.Direct

@[expose] public section

/-!
# Exact independent product without a general orbit-table premise

A complete archive of child replies is enough. The only remaining
queries are intersections of cosets in the actual independent product.
-/

namespace GI.Position.Batches.Context.Corrections

open BudgetTest GI.FiniteAlgebra.Transport WreathAction

universe u v
variable {F V C T : Type*} {H : Type u} [Field F] [Group H] [Group T] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {M Y : Subgroup H} {U : Submodule F V}
  {G X : Type v} [Group G] [DecidableEq G] [DecidableEq X]
  (E : D.Corrections M U) (w : M →* Wreath G X) (t : ℕ) [Fintype X] (d : Tables.Subset.Domain X)
  (s : List (D.batchGroup M U)) (x y : U) (hu : U = D.orbitSpan Y x.val)
  (hc : D.Commutes Y M)
  (ψ : T →* Y)
  (a : E.ArchiveOver w t d.points s x y hu hc ψ) (b : List T)
  [Finite M] (hs : listGroup s = ⊤) (hb : listGroup b = ⊤)
  (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t)

open GI.Position.Batches.Coupling

def finish : Tables.Subset.Plan (D.batchGroup M U × T)
    (Option (GeneratorCoset (D.batchGroup M U × T))) :=
  (direct (D.batchMap U w) d t s b hs hb).run (entry w t d.points s a.data)

include hs hl in
theorem archive_cells :
    Tables.Subset.meaning (entry w t d.points s a.data) = E.overTable w t x y ψ := by
  have hn : d.points.length = Nat.card X :=
    (Tables.Subset.points_length d).trans Nat.card_eq_fintype_card.symm
  exact funext fun i => funext fun j =>
    E.entry_over w t d.points s x y hu hc ψ a hs d.full hn hl i j

variable (service : ∀ q : Pair (D.batchGroup M U × T), q.Reply)

include hl in
theorem finish_exact {I : Finset X} (hI : I.Nonempty) (ht : I.card ≤ t)
    (g : D.batchGroup M U) (v : T) :
    (g,v) ∈ answers ((E.finish w t d s x y hu hc ψ a b hs hb).run service) ↔
      E.passes x y g (ψ v).val (E.extraFor w t .budget) := by
  have he := E.archive_cells w t d s x y hu hc ψ a hs hl
  have hr := (E.over_compatible w t x y hu hc ψ).ternary
  rw [← he] at hr
  rw [finish,Tables.Subset.Solver.exact _ _ hr,he]
  exact E.table_matches hc w t x y hu hI ht (g,ψ v)

omit [Finite M] in
theorem finish_count :
    ((E.finish w t d s x y hu hc ψ a b hs hb).requests service).length ≤
      2^(24*Fintype.card X+9) :=
  ((direct (D.batchMap U w) d t s b hs hb).count _ _).trans
    (direct_bound _ _ _ _ _ hs hb)

omit [Finite M] in
theorem finish_short : Short ((E.finish w t d s x y hu hc ψ a b hs hb).run service) :=
  (direct (D.batchMap U w) d t s b hs hb).short _ _

end GI.Position.Batches.Context.Corrections
