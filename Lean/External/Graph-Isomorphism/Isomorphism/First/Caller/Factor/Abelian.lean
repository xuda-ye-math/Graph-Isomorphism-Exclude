module

public import GIMachine.First.Factor.Abelian
public import Isomorphism.First.Caller.Image.Finder
public import GIReduce.Table.Fixed.Direct

@[expose] public section

/-!
# Testing the first normal subgroup for commutativity
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables

variable {d a : ℕ} {x : Fixed.ImageTask d a} (F : Fixed.First x)

def abelianBit := @decide (IsMulCommutative F.U) F.decideAbelian

def abelianInput : First.Factor.Test := ⟨x.b,F.gens.map x.P.subtype⟩

theorem abelian_test : (abelianInput F).abelian = abelianBit F := by
  let _ := F.decideAbelian
  let S := Fixed.Scope.self x.base
  apply Bool.eq_iff_iff.mpr
  change Service.trivial (NormalList.commutators (F.gens.map x.P.subtype)
    (F.gens.map x.P.subtype)) = true ↔ _
  rw [← First.Atom.Grow.commutators_map,
    First.Atom.Grow.trivial_map x.P.subtype x.P.subtype_injective,
    abelianBit,decide_eq_true_eq,← F.abelian,← F.factor.test_iff S]
  rw [Fixed.Factor.test,List.all_eq_true,Service.trivial,List.all_eq_true]
  simp only [decide_eq_true_eq,Fibers.member_spec S.base F.factor.lower,F.factor.low,
    Subgroup.mem_bot]
  rfl

structure AbelianRoutine where
  program : ℕ → Program
  A : ℕ
  b : ℕ
  run : ∀ k {d a : ℕ} {x : Fixed.ImageTask d a} (F : Fixed.First x) (s : State),
    First.high k s →
    RunsTo (program k) (s.set 0 (firstData F)) (s.set 0 (abelianBit F :: firstData F))
      (A*((firstData F).length+2)^b)

theorem abelian_exists : Nonempty AbelianRoutine := by
  obtain ⟨P,A,b,run⟩ := First.Factor.Test.program
  refine ⟨P,A,b,?_⟩
  intro k d a x F s hs
  have h := run k (abelianInput F) s hs
  rw [First.Factor.Test.output,abelian_test] at h
  exact h.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

noncomputable def abelianRoutine : AbelianRoutine := Classical.choice abelian_exists

end GI.Graph.FirstPlans.Frame.Layers
