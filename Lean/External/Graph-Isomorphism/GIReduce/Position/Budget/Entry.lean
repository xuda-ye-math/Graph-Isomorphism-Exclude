module

public import GIReduce.Position.Budget.Piece
public import GIReduce.Position.Budget.Price
public import GITheory.Position.Budget.Table

@[expose] public section

/-!
# From saved vector answers to a complete cell

No new child calls occur when merging the pieces. The proof uses
ternary closure of their union via the product table.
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
  (service : ∀ q : Child F Y U, q.Reply)
  [Finite M] [Finite X] (hs : listGroup s = ⊤) (hx : ∀ i, i ∈ xs)
  (hn : xs.length = Nat.card X) (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t)

section Target

variable {T : Type*} [Group T]

abbrev leftAction : RightAction (D.batchGroup M U × T) (Eligible X t) :=
  (eligible (D.batchMap U w) t).comap (MonoidHom.fst _ _)

def pieces (l : List (Record X (D.batchGroup M U) T)) (i j : Eligible X t) :=
  let f := D.batchMap U w
  l.map (piece f i.val j.val (generators f i.val s xs.length t))

def entry (l : List (Record X (D.batchGroup M U) T)) (i j : Eligible X t) :=
  GeneratorCoset.merge (pieces w t xs s l i j)

omit [Finite X] [Finite M] in
theorem pieces_iff (l : List (Record X (D.batchGroup M U) T)) (i j : Eligible X t)
    (hg : listGroup (generators (D.batchMap U w) i.val s xs.length t) =
      kernel (D.batchMap U w) i.val) (p : D.batchGroup M U × T) :
    p ∈ (⋃ b ∈ pieces w t xs s l i j, answers b) ↔
      (leftAction (D := D) (U := U) w t).act i p = j ∧ Serves w l j.val p.1 p.2 := by
  let f := D.batchMap U w
  let b := generators f i.val s xs.length t
  have he : (leftAction (D := D) (U := U) w t).act i p = j ↔
      (BudgetTest.action f).act i.val p.1 = j.val := Subtype.ext_iff
  rw [he]
  constructor
  · intro h
    obtain ⟨q,hq,h⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨⟨⟨r,a⟩,u⟩,hr,rfl⟩ := List.mem_map.mp hq
    obtain ⟨e,hrj,ha,hv⟩ := (piece_iff f i.val j.val b hg _ p.1 p.2).mp h
    change r = j.val at hrj
    subst r
    exact ⟨e,a,u,hr,ha,hv⟩
  · rintro ⟨e,a,u,hr,ha,hv⟩
    exact Set.mem_iUnion₂.mpr ⟨_,List.mem_map_of_mem hr,
      (piece_iff f i.val j.val b hg _ p.1 p.2).mpr ⟨e,rfl,ha,hv⟩⟩

end Target

include hs hx hn hl in
theorem pieces_saved (a : E.Archive w t xs s x y hu hc) (i j : Eligible X t) :
    (⋃ b ∈ pieces w t xs s a.data i j, answers b) =
      E.table (Y := Y) w t x y i j := by
  let : Finite (D.batchGroup M U) := batch_finite
  have hg := generated (D.batchMap U w) i.val s _ t hs hn
    (fun i => (restricted_image w i).trans (hl i))
  have hj : j.val ∈ rows xs t := (mem_rows _ _ hx _).mpr (hn.symm ▸ j.property)
  ext p
  rw [pieces_iff _ _ _ _ _ _ _ hg, E.serves_saved w t xs s x y hu hc hs hn hl a _ hj]
  rfl

include hs hx hn hl in
theorem entry_saved (a : E.Archive w t xs s x y hu hc) (i j : Eligible X t) :
    answers (entry w t xs s a.data i j) =
      E.table (Y := Y) w t x y i j := by
  have he := E.pieces_saved w t xs s x y hu hc hs hx hn hl a i j
  have hT : TernaryClosed (E.table (Y := Y) w t x y i j) :=
    fun _ _ _ a b c => (E.table_compatible hu hc w t x y).ternary a b c
  rw [← he] at hT
  exact (GeneratorCoset.merge_correct _ hT).trans he

include hs hx hn hl in
theorem entry_correct (i j : Eligible X t) :
    answers (entry w t xs s ((E.prepare w t xs s x y hu hc).run service) i j) =
      E.table (Y := Y) w t x y i j := by
  rw [prepare,Query.run_bind,Query.run]
  exact E.entry_saved w t xs s x y hu hc hs hx hn hl _ i j

end GI.Position.Batches.Context.Corrections
