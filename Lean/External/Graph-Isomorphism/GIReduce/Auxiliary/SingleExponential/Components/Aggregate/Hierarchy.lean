module

public import GIReduce.Auxiliary.SingleExponential.Components.Aggregate.Charge
public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Hierarchy
public import GIReduce.Auxiliary.SingleExponential.Components.Movement

@[expose] public section

/-!
# Generating the parent stabilizer from the rectangle scan

For each row sharing the chosen parent, keep its transporter.
For every other row put the identity in the same slot. Together with
the stabilizer of the initial rectangle these generate exactly the
parent stabilizer, with no alteration of the ambient ordering.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Aggregate

open GI.Auxiliary.Residue Ideals Covering Module

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] [DecidableEq W] {P R : Family F G W} {V : Submodule F W}
    {x y : W} {d : Hand} {o : Orbit P R} {a : o.Index} {D : Deck G}

variable (d : Hand) (o : Orbit P R) (a : o.Index) (l : List G) (hl : listGroup l = ⊤)

def step (i : o.Index) :=
  if parent d o i = parent d o a then o.representative l hl a i else 1

theorem member (i : o.Index) : step d o a l hl i ∈ stabilizer d o a := by
  rw [step]
  split
  · rename_i e
    exact (parent_move d o a _).symm.trans (by rw [o.moves,e])
  · exact Subgroup.one_mem _

def extra := (List.finRange o.count).map (step d o a l hl)

theorem generate :
    listGroup (Sift.stabilizerList o.action a l ++ extra d o a l hl) = stabilizer d o a := by
  rw [listGroup_append,o.stabilizer l hl]
  apply le_antisymm
  · apply sup_le (inside d o a)
    apply (Subgroup.closure_le _).mpr
    rintro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact member d o a l hl i
  · intro g hg
    let i := o.action.act a g
    let t := o.representative l hl a i
    have e : parent d o i = parent d o a := (parent_move d o a g).trans hg
    have ht : t ∈ listGroup (extra d o a l hl) := by
      apply Subgroup.subset_closure
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,ite_eq_left e⟩
    have hk : g * t⁻¹ ∈ o.K a := by
      change o.action.act a (g * t⁻¹) = a
      rw [o.action.act_mul]
      exact (o.action.act_eq_iff i a t⁻¹).mpr (by rw [inv_inv]; exact o.moves l hl _ _)
    rw [← inv_mul_cancel_right g t]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hk) (Subgroup.mem_sup_right ht)

def hierarchy : Hierarchy G where
  K := o.K a
  H := stabilizer d o a
  sub := inside d o a
  k := Sift.stabilizerList o.action a l
  p := Sift.stabilizerList o.action a l ++ extra d o a l hl
  l := l
  low := o.stabilizer l hl a
  high := generate d o a l hl
  top := hl

theorem shared :
    (∑ i, if parent d o i = parent d o a then 1 else 0) =
      (o.K a).relIndex (stabilizer d o a) := by
  have e : (↑(Finset.univ.filter (fun i => parent d o i = parent d o a)) : Set o.Index) =
      orbit o.action a (stabilizer d o a) := by
    ext i
    rw [Finset.mem_coe,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    obtain ⟨g,rfl⟩ := o.trans a i
    constructor
    · exact fun h => ⟨g,(parent_move d o a g).symm.trans h,rfl⟩
    · rintro ⟨k,hk,e⟩
      rw [← e,parent_move]
      exact hk
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
    ← Set.ncard_coe_finset,e,orbit_size]
  rfl

theorem index [Finite G] :
    o.count / (o.K a).relIndex (stabilizer d o a) = (stabilizer d o a).index := by
  rw [← incidence d o a,Subgroup.relIndex,Nat.mul_div_cancel_left _ Subgroup.index_pos]

end GI.Auxiliary.SingleExponential.Components.Aggregate
