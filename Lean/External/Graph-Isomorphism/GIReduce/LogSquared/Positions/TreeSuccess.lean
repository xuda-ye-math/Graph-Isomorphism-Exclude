module

public import GIReduce.LogSquared.Positions.TreeMatch

@[expose] public section

/-!
# A successful branch retains the entire source group and one corrected tail
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Batch
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (K : Subgroup S) (x y : V)

abbrev sourceGroup := R.batchGroup ⊤ (R.orbitSpan K x)

structure Success where
  tail : S
  unit : Cˣ
  carries : (R.orbitSpan K x).map (R.move tail unit).toLinearMap = R.orbitSpan K y
  gens : List (sourceGroup R K x)
  top : listGroup gens = ⊤
  short : 2^gens.length ≤ Nat.card S

inductive Step where
  | reject (empty : mixedSet R.action C x y = ∅)
  | accept (data : Success R K x y)

variable [K.Normal]

def prepare (q : Stack.Reply (fiber R (R.orbitSpan K x) (R.orbitSpan K y)))
    (lift : S → Cˣ)
    (ok : ∀ t, R.aligns (R.orbitSpan K x) (R.orbitSpan K y) t →
      (R.orbitSpan K x).map (R.move t (lift t)).toLinearMap = R.orbitSpan K y) :
    Step R K x y := by
  cases he : q.answer with
  | none =>
    apply Step.reject
    have hh := necessary R K x y
    rw [← q.sound,he] at hh
    exact Set.eq_empty_of_subset_empty hh
  | some c =>
    have ht : RightSet (listGroup c.generators) c.rep = fiber R (R.orbitSpan K x)
        (R.orbitSpan K y) := (congrArg answers he.symm).trans q.sound
    have hg := source_group R _ _ ht
    refine Step.accept ⟨c.rep,lift c.rep,ok c.rep ?_,GI.Service.fullList _ _ hg,
      GI.Service.fullList_eq _ _ _,?_⟩
    · exact (show c.rep ∈ fiber R (R.orbitSpan K x) (R.orbitSpan K y) by
        rw [← ht]; exact mem_rightSet_self _ _)
    · rw [GI.Service.fullList,GI.Service.liftList_length]
      exact q.short c he

variable {R K x y} (q : Success R K x y)

def Success.target := (R.move q.tail q.unit).symm y

theorem Success.target_span :
    R.orbitSpan K q.target = R.orbitSpan K x := common R K x y q.carries

def Success.inside : R.orbitSpan K x :=
  ⟨q.target,q.target_span ▸ R.source_mem K q.target⟩

end Batch

end Mixed
end GI.LogSquared.Positions
end

