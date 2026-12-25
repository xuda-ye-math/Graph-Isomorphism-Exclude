module

public import GITheory.Position.Batches.Alignment
public import GIReduce.Position.Budget.Child

@[expose] public section

/-!
# Full alignment information for a vector branch

A nonempty transporter provides a single representative and generators
of its left stabilizer. Removing the tail recovers the eligible subgroup
exactly, so one can use this generator list without scanning the batch
group or repeating a vector request for each successful alignment.
-/

namespace GI.Position.Batches.Context

open Module GI.FiniteAlgebra.Transport BudgetTest

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) (M : Subgroup H) (U W : Submodule F V) (z : H)

def alignSet : Set M := {m | D.aligns U W (m.val*z)}

theorem alignSet_iff {m : M} (hm : m ∈ D.alignSet M U W z) (g : M) :
    g*m ∈ D.alignSet M U W z ↔ g.val ∈ D.batchGroup M U := by
  obtain ⟨u,hu⟩ := hm
  change D.aligns U W (g.val*m.val*z) ↔ _
  rw [mul_assoc]
  constructor
  · exact D.strip_last hu g
  · rintro ⟨_,v,hv⟩
    obtain ⟨w,hw⟩ := D.move_mul g.val (m.val*z) v u
    exact ⟨w,by rw [← hw]; exact carry_mul hv hu⟩

theorem alignSet_coset {m : M} (hm : m ∈ D.alignSet M U W z) :
    D.alignSet M U W z = RightSet ((D.batchGroup M U).comap M.subtype) m := by
  ext g
  have h := D.alignSet_iff M U W z hm (g*m⁻¹)
  rw [inv_mul_cancel_right] at h
  exact h

theorem alignSet_ternary : TernaryClosed (D.alignSet M U W z) := by
  intro g h k hg hh hk
  rw [D.alignSet_coset M U W z hh] at hg hk ⊢
  rw [mem_rightSet,mul_assoc]
  exact Subgroup.mul_mem _ hg hk

structure SpanReply where
  answer : Option (GeneratorCoset M)
  sound : answers answer = D.alignSet M U W z
  short : Short answer

theorem spanReply_exists [Finite M] : Nonempty (D.SpanReply M U W z) := by
  obtain ⟨a,ha,hs⟩ := short_answer (D.alignSet_ternary M U W z)
  exact ⟨a,ha,hs⟩

variable (c : GeneratorCoset M) (hc : c.solutions = D.alignSet M U W z)

include hc in
theorem rep_aligns : D.aligns U W (c.rep.val*z) := by
  show c.rep ∈ D.alignSet M U W z
  rw [← hc]
  exact mem_rightSet_self _ _

include hc in
theorem span_generates : listGroup (c.generators.map M.subtype) = D.batchGroup M U := by
  have ht := hc.trans (D.alignSet_coset M U W z (D.rep_aligns M U W z c hc))
  have hg := (rightSet_eq_iff _ _ _ _).mp ht
  rw [listGroup_map,hg.1,Subgroup.map_comap_eq,Subgroup.subtype_range]
  exact inf_eq_right.mpr (show D.batchGroup M U ≤ M from inf_le_left)

end GI.Position.Batches.Context
