module

public import GIReduce.Position.Batches.Mixed.Table
public import GIReduce.Position.Batches.Mixed.Link
public import GIReduce.Position.Budget.Restore

@[expose] public section

/-!
# From mixed input generators to a relaxed transporter

Feed the saved table directly into the subset solver on the parent
position domain. The outer solver issues only coset intersections in
the actual group. Its output is short and the restoration theorem
applies to that very output.
-/

noncomputable section

namespace GI.Position.Batches.Mixed

open Tables GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module BudgetTest Coupling WreathAction

variable {G X L P : Type} {ι F V C : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group L] [Field F] [AddCommGroup V] [Module F V] [Ring C]
  [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {A : Layout G X ι} {η : L →* A.ambient} {t : ℕ} (R : Presentation A η P t)
  (p : Roster ((subsets A.action).comap η)) (D : Context F A.ambient V C)
  (hc : A.LocalCommutes D)
  (cover : ∀ I : Finset X, I.Nonempty → I.card ≤ t → ∃ B ∈ p.points, I ⊆ B)
  [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F]
  {c k m n : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
  (e : Basis (Fin k) (ZMod c) F) (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (x y : V)

abbrev Reply := Both (MatrixReply p D hc cover x) (Pair.Reply (H := L))

abbrev Question := (Σ i, RowQuestion p D x i) ⊕ Pair L

def recursive (q : Question p D x) : Option (Σ i, VectorQuestion p D x i) :=
  q.getLeft?.bind (childRequest p D x)

namespace Presentation

def positionsDomain : Tables.Subset.Domain X := ⟨R.positions,R.distinct,R.complete⟩

def relax : Query (Reply p D hc cover x) (Option (GeneratorCoset L)) :=
  link (R.table p D hc cover e a b x y)
    (Family.outerSolver η p R.positionsDomain R.actual R.actual_top).run

variable (f : ∀ q, Reply p D hc cover x q)

theorem relax_short : Short ((R.relax p D hc cover e a b x y).run f) := by
  rw [relax,link_run]
  exact Family.outer_short η p _ _ _ _ _

variable [Finite G] [Finite L] (hB : ∀ B ∈ p.points, B.Nonempty) (hp : 0 < t)

include hB hp in
theorem relax_exact :
    answers ((R.relax p D hc cover e a b x y).run f) =
      (A.batchFamily η p D hc t cover).relaxed x y (R.corrections D e a b x) η := by
  rw [relax,link_run]
  exact (A.batchFamily η p D hc t cover).outer_exact x y _ η p (fun _ => Iff.rfl) _ _ _ _ _
    (R.table_exact p D hc cover e a b x y (first f) hB hp)

theorem relax_children {k : ℕ} (h : ∀ B ∈ p.points, children B.card t ≤ k) :
    (((R.relax p D hc cover e a b x y).requests f).filterMap
      (recursive p D x)).length ≤ p.points.length^2*k := by
  exact (congrArg List.length (link_left f (R.table p D hc cover e a b x y)
    (Family.outerSolver η p R.positionsDomain R.actual R.actual_top).run
    (childRequest p D x))).le.trans
    (R.table_children p D hc cover e a b x y (first f) h)

theorem relax_count {k : ℕ} (h : ∀ B ∈ p.points, requests B.card t ≤ k) :
    ((R.relax p D hc cover e a b x y).requests f).length ≤
      p.points.length^2*k + 2^(20*Fintype.card X+7) :=
  link_count f _ _ (R.table_count p D hc cover e a b x y (first f) h)
    (fun _ => Family.outer_count η p _ _ _ _ _)

include R in
omit [Finite L] [DecidableEq G] [Fintype P] [DecidableEq P] in
theorem local_order (i : X) : Nat.card (localMap A.action i).range ≤ 2^t := by
  have h : (localMap A.action i).range ≤ A.locals (A.color i) := by
    rintro _ ⟨u,rfl⟩
    exact A.local_mem u.val i
  exact (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h)).trans (R.sizes i)

include hB hp in
theorem restore [Finite F] [DecidableEq L] (hd : Fintype.card X ≤ 2^t) :
    match (R.relax p D hc cover e a b x y).run f with
    | none => mixedSet (D.action.comap η) C x y = ∅
    | some q => Family.Verified x y η (R.domain.restrict η R.injective) R.positions b a D t q := by
  rw [relax,link_run]
  exact (A.batchFamily η p D hc t cover).outer_restore x y _ η p (fun _ => Iff.rfl)
    R.positionsDomain R.actual R.actual_top _ _
    (R.table_exact p D hc cover e a b x y (first f) hB hp)
    (R.domain.restrict η R.injective) b a rfl A.ambient.subtype_injective R.injective hp hd
    R.local_order

end Presentation
end GI.Position.Batches.Mixed
