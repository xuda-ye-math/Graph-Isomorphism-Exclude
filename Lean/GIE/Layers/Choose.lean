module

public import GIE.Descent.State
public import Isomorphism.LogSquared.QuotientRAM.FactorRequest

@[expose] public section

/-! # The first chief factor supplementing the target -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.FiniteAlgebra.Transport GIE.Labels GI.LogSquared
open GI.LogSquared.QuotientChief GIE.Machine
open scoped Classical

variable (q : Gap)

abbrev R := listGroup q.group

def cover : Cover (Fin q.b) where
  group := q.R
  generators := asMembers _ q.group rfl
  generated := asMembers_generated _ _ _
  denominator := ⊥
  normal := Subgroup.normal_bot
  relations := []
  denominator_generated := by simp [listGroup]

def target : List q.R :=
  q.theta.attach.map fun x => ⟨x.val, q.strict.le (Subgroup.subset_closure x.property)⟩

abbrev P := listGroup q.target

theorem target_val : q.target.map q.R.subtype = q.theta := by
  simp [target,Function.comp_def]

theorem P_map : q.P.map q.R.subtype = listGroup q.theta := by
  rw [P,← listGroup_map,target_val]

theorem top_map : (⊤ : Subgroup q.R).map q.R.subtype = q.R := by
  ext x
  exact ⟨fun h => Subgroup.map_subtype_le _ h,fun h => ⟨⟨x,h⟩,Subgroup.mem_top _,rfl⟩⟩

theorem proper : q.P ≠ ⊤ := by
  intro e
  exact q.strict.ne (q.P_map.symm.trans (by rw [e,top_map]))

abbrev term (j : ℕ) : Subgroup q.R := (stage q.cover j).group

instance term_normal (j : ℕ) : (q.term j).Normal := (stage q.cover j).normal

abbrev family (j : ℕ) : List q.R := (stage q.cover j).gens

theorem family_exact (j : ℕ) : listGroup (q.family j) = q.term j :=
  (stage q.cover j).generated

theorem zero : q.term 0 = ⊥ := rfl

abbrev span := QuotientChief.length q.cover

def found (i : Fin q.span) := q.P ⊔ q.term (i.val+1) = ⊤

theorem possible : ∃ i, q.found i := by
  have e : q.term q.span = ⊤ := last q.cover
  have a : q.span ≠ 0 := by
    intro h
    have u := congrArg (fun k => q.P ⊔ q.term k) h
    rw [e,zero,sup_top_eq,sup_bot_eq] at u
    exact q.proper u.symm
  refine ⟨⟨q.span-1,by omega⟩,?_⟩
  change q.P ⊔ q.term (q.span-1+1) = ⊤
  rw [Nat.sub_add_cancel (by omega),e,sup_top_eq]

def pick : Fin q.span := GIE.Machine.first q.possible

abbrev B := q.term q.pick.val
abbrev U := q.term (q.pick.val+1)
abbrev J := q.P ⊔ q.B

theorem supplement : q.P ⊔ q.U = ⊤ := first_hit q.possible

theorem incomplete : q.J ≠ ⊤ := by
  by_cases h : q.pick.val = 0
  · rw [J,B,h,zero,sup_bot_eq]
    exact q.proper
  let j : Fin q.span := ⟨q.pick.val-1,by have := q.pick.isLt; omega⟩
  have e : ¬ q.found j := first_miss q.possible j (show j.val < q.pick.val by dsimp [j]; omega)
  exact fun a => e (by
    change q.P ⊔ q.term (q.pick.val-1+1) = ⊤
    rw [Nat.sub_add_cancel (by omega)]
    exact a)

theorem chief : ChiefStep q.B q.U := link q.cover q.pick.isLt

abbrev low := Dispatch.low q.cover q.pick.val

def comm := Dispatch.comm q.cover q.pick.val

def abelian (h : q.comm) : Abelian q.low := Dispatch.elementary q.cover q.pick h

def product (h : ¬q.comm) : Piece q.low := Dispatch.product q.cover q.pick h

end GIE.Descent.Gap
