module

public import GIReduce.Auxiliary.SingleExponential.Input
public import GIReduce.Algebra.Finite.RowBasis

@[expose] public section

/-!
# Recovering a unit after compression

Run the fixed-label two-copy calculation on the representative actually
returned. The two rank exits use only elimination on the supplied lists.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential

open GI.Position GI.Position.Batches GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

universe u w

variable {F : Type w} {V C : Type u} {G X : Type} [Field F] [Group G]
  [AddCommGroup V] [Module F V] [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V]
  [IsScalarTower F Cᵐᵒᵖ V] (q : Input F G X V C)

theorem representative (r : q.Reply) (a : GeneratorCoset G) (h : r.answer = some a) :
    a.rep ∈ q.solutions := by
  rw [← r.sound,h]
  exact mem_rightSet_self _ _

section

variable [DecidableEq F] {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (e : Basis (Fin k) (ZMod p) F)

def atLabel (g : G) := q.D.correction e q.a q.b q.source q.target g

theorem success (g : G) : (atLabel q e g).isSome ↔ g ∈ q.solutions :=
  q.check_iff e g

theorem carries {g : G} {u : Cˣ} (h : atLabel q e g = some u) :
    (rowSpan F q.source).map (q.D.move g u).toLinearMap = rowSpan F q.target :=
  q.D.correction_some e q.a q.b q.source q.target g h

def recover (r : q.Reply) : Option (GeneratorCoset G × Cˣ) :=
  r.answer.bind fun a => (atLabel q e a.rep).map (Prod.mk a)

theorem recover_map (r : q.Reply) : (recover q e r).map Prod.fst = r.answer := by
  unfold recover
  cases h : r.answer with
  | none => rfl
  | some a =>
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp
      ((success q e _).mpr (representative q r a h))
    rw [Option.bind_some,hu]
    rfl

def corrected (r : q.Reply) : Corrected q where
  answer := recover q e r
  exact := by rw [recover_map,r.sound]
  short := by rw [recover_map]; exact r.short
  carries := by
    intro a u h
    obtain ⟨b,_,hb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp hb
    cases he
    exact carries q e hv

theorem corrected_exact (r : q.Reply) : (corrected q e r).forget.answer = r.answer :=
  recover_map q e r

end

variable [DecidableEq F]

def rowRank (rs : List V) := (basisRows q.b rs).length

theorem rank_eq (rs : List V) : rowRank q rs = finrank F (rowSpan F rs) := by
  obtain ⟨_,he,hi⟩ := basisRows_correct q.b rs
  rw [← he,rowSpan_range,finrank_span_eq_card hi,Fintype.card_fin]
  rfl

theorem rank_le (rs : List V) : rowRank q rs ≤ q.n := (basisRows_correct q.b rs).1

theorem rank_zero (rs : List V) : rowRank q rs = 0 ↔ rowSpan F rs = ⊥ := by
  let : Module.Finite F V := Module.Finite.of_basis q.b
  rw [rank_eq,Submodule.finrank_eq_zero]

theorem equal_rank {g : G} (h : g ∈ q.solutions) : rowRank q q.source = rowRank q q.target := by
  obtain ⟨u,hu⟩ := h
  rw [rank_eq,rank_eq]
  exact ((q.D.move g u).ofSubmodules _ _ hu).finrank_eq

def unequal (h : rowRank q q.source ≠ rowRank q q.target) : Corrected q where
  answer := none
  exact := by
    change ∅ = q.solutions
    exact Set.eq_empty_iff_forall_notMem.mpr (fun _ hg => h (equal_rank q hg)) |>.symm
  short := fun _ h => by contradiction
  carries := fun _ _ h => by contradiction

variable [Fintype X] [DecidableEq X] [DecidableEq G]

def zero (hs : rowRank q q.source = 0) (ht : rowRank q q.target = 0) : Corrected q := by
  let : Finite G := q.finite_group
  let l := compressWith q.member q.gens
  have he : listGroup l = ⊤ := (listGroup_compressWith q.member_spec q.gens).trans q.top
  have all (g : G) : (rowSpan F q.source).map (q.D.move g 1).toLinearMap =
      rowSpan F q.target := by
    rw [(rank_zero q _).mp hs,(rank_zero q _).mp ht,Submodule.map_bot]
  refine ⟨some (⟨l,1⟩,1),?_,?_,?_⟩
  · change RightSet (listGroup l) 1 = q.solutions
    rw [he]
    exact Set.ext fun g => ⟨fun _ => ⟨1,all g⟩,fun _ => Subgroup.mem_top _⟩
  · intro a ha
    cases Option.some.inj ha
    exact (compressWith_order q.member_spec q.gens).trans (Subgroup.card_le_card_group _)
  · intro a u h
    cases Option.some.inj h
    exact all _

end GI.Auxiliary.SingleExponential
