module

public import GIReduce.Position.Budget.Span
public import GIReduce.Position.Batches.Transversal
public import GIReduce.Position.Batches.Candidates
public import GIReduce.Query.Saved

@[expose] public section

/-!
# Decomposing a span problem over a subgroup

Attach the right tail to each nonempty answer on the subgroup. The union
over any covering list of tails is the full transporter, even for repeated
tails and independently chosen descriptions of equal solution sets.
-/

namespace GI.Position.Batches.Context

open Module GI.FiniteAlgebra.Transport BudgetTest

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) (M : Subgroup H) (U W : Submodule F V) (z : H)

open Coupling

variable (K : Subgroup H) (hk : K ≤ M) (rs : List M)

abbrev Part (r : M) := D.SpanReply K U W (r.val*z)

def savePart (r : M) (a : D.Part M U W z K r) := placed (Subgroup.inclusion hk) r a.answer

abbrev Parts := Query.Saved (D.savePart M U W z K hk) id rs

variable (hr : Covers (K.comap M.subtype) rs) (A : D.Parts M U W z K hk rs)

def spans := A.data.flatMap Prod.snd

theorem part_iff (r : M) (a : D.Part M U W z K r) (g : M) :
    (∃ c ∈ D.savePart M U W z K hk r a, g ∈ c.solutions) ↔
      g*r⁻¹ ∈ K.comap M.subtype ∧ g ∈ D.alignSet M U W z := by
  rw [savePart,placed_iff,a.sound]
  constructor
  · rintro ⟨k,hk',rfl⟩
    rw [mul_inv_cancel_right]
    refine ⟨k.property,?_⟩
    change D.aligns U W (k.val*r.val*z)
    rw [mul_assoc]
    exact hk'
  · rintro ⟨h,hg⟩
    refine ⟨⟨(g*r⁻¹).val,h⟩,?_,?_⟩
    · change D.aligns U W ((g*r⁻¹).val*(r.val*z))
      rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,inv_mul_cancel_left]
      exact hg
    · change g*r⁻¹*r = g
      exact inv_mul_cancel_right _ _

include hr in
theorem spans_union :
    (⋃ a ∈ D.spans M U W z K hk rs A, a.solutions) = D.alignSet M U W z := by
  ext g
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨c,hc,hg⟩
    obtain ⟨⟨r,l⟩,hl,hcl⟩ := List.mem_flatMap.mp hc
    obtain ⟨a,ha⟩ := A.valid _ hl
    change D.savePart M U W z K hk r a = l at ha
    exact ((D.part_iff M U W z K hk r a g).mp ⟨c,by rw [ha]; exact hcl,hg⟩).2
  · intro hg
    obtain ⟨r,hr',hgr⟩ := hr g
    obtain ⟨a,ha⟩ := A.get hr'
    obtain ⟨c,hc,hg'⟩ := (D.part_iff M U W z K hk r a g).mpr ⟨hgr,hg⟩
    exact ⟨c,List.mem_flatMap.mpr ⟨_,ha,hc⟩,hg'⟩

include hr in
theorem mergeSpans :
    answers (GeneratorCoset.mergeSuccesses (D.spans M U W z K hk rs A)) =
      D.alignSet M U W z := by
  have h := D.spans_union M U W z K hk rs hr A
  exact (GeneratorCoset.mergeSuccesses_correct _ (h.symm ▸ D.alignSet_ternary M U W z)).trans h

end GI.Position.Batches.Context
