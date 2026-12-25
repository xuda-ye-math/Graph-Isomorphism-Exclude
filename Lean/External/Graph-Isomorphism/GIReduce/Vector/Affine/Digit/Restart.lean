module

public import GIReduce.Vector.Affine.Digit.Compare

@[expose] public section

/-!
# Exact recovery after one digit test

The projected coset only imposes a necessary condition. In a successful
branch its subgroup becomes the next input and the witness shifts the
target. Multiplication on the right recovers the full original answer.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace Restriction

open GI.FiniteAlgebra.Transport

variable [DecidableEq P] {C : N.Restriction} {v : N.V}

namespace Problem

variable (T : C.Problem v)

def done (h : ∀ g ∈ T.S, N.action.act g v = v) : Dispatch.Result T.solutions 0 1 := by
  let _ := N.coords.decEq
  if e : v = T.target then
    refine .leaf (some ⟨T.gens,1⟩) ?_
    ext g
    change g ∈ RightSet T.S 1 ↔ g ∈ T.S ∧ N.action.act g v = T.target
    rw [mem_rightSet,inv_one,mul_one]
    exact ⟨fun hg => ⟨hg,(h g hg).trans e⟩,And.left⟩
  else
    refine .leaf none (Set.eq_empty_of_forall_notMem ?_).symm
    exact fun g hg => e ((h g hg.1).symm.trans hg.2)

variable (b : GeneratorCoset T.S)

def next : C.Problem v where
  gens := N.domain.reduce (b.generators.map T.S.subtype)
  target := N.action.act b.rep.val⁻¹ T.target
  stable := by
    rw [Service.Domain.reduce_eq,listGroup_map]
    exact fun g hg => T.stable _ (Subgroup.map_subtype_le _ hg)
  compatible := T.shift b.rep

theorem next_eq : (T.next b).S = (listGroup b.generators).map T.S.subtype :=
  (N.domain.reduce_eq _).trans (listGroup_map _ _)

theorem next_mem (g : N.G) :
    g ∈ (T.next b).solutions ↔ g ∈ (T.next b).S ∧ N.action.act (g*b.rep.val) v = T.target := by
  change (g ∈ (T.next b).S ∧ N.action.act g v = N.action.act b.rep.val⁻¹ T.target) ↔ _
  rw [N.action.act_mul]
  exact and_congr_right' (eq_comm.trans (N.action.vectors.act_eq_iff _ _ _).symm)

variable (z : T.Violation) (E : Short.Engine)

theorem failure (h : (z.compare E).1 = none) : T.solutions = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro g hg
  have he := z.complete_answer E ⟨g,hg.1⟩ hg.2
  rw [h] at he
  exact he

theorem smaller (h : (z.compare E).1 = some b) : 2 * Nat.card (T.next b).S ≤ Nat.card T.S := by
  rw [T.next_eq,← Nat.card_congr ((listGroup b.generators).equivMapOfInjective
    T.S.subtype T.S.subtype_injective).toEquiv]
  exact (subgroup_doubles (lt_top_iff_ne_top.mpr (z.strict E h))).trans
    Subgroup.card_top.le

theorem exact (h : (z.compare E).1 = some b) :
    (fun g => g*b.rep.val) '' (T.next b).solutions = T.solutions := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨hm,he⟩ := (T.next_mem _ g).mp hg
    rw [T.next_eq] at hm
    exact ⟨T.S.mul_mem (Subgroup.map_subtype_le _ hm) b.rep.property,he⟩
  · intro hx
    let t : T.S := ⟨x,hx.1⟩
    have hm := z.complete_answer E t hx.2
    rw [h] at hm
    refine ⟨x*b.rep.val⁻¹,(T.next_mem _ _).mpr ⟨?_,?_⟩,inv_mul_cancel_right _ _⟩
    · rw [T.next_eq]
      exact ⟨t*b.rep⁻¹,hm,rfl⟩
    · rw [inv_mul_cancel_right]
      exact hx.2

end Problem
end Restriction
end GI.Vector.Affine.Frame
