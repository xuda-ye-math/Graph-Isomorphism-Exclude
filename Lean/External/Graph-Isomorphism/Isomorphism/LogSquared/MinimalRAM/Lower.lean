module

public import Isomorphism.LogSquared.MinimalRAM.Elimination

@[expose] public section

/-! # One uniform descent step through either kind of chief factor -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



open QuotientChief.Dispatch

variable {m : ℕ} (c : Cover (Fin m))

abbrev gens (j : ℕ) : List c.group := (stage c j).gens

theorem generated (j : ℕ) : listGroup (gens c j) = (stage c j).group := (stage c j).generated

def commList (l : List c.group) :=
  NormalList.bracket c.action (List.finRange m) c.generators l l

theorem commList_eq (l : List c.group) [(listGroup l).Normal] :
    listGroup (commList c l) = ⁅listGroup l,listGroup l⁆ :=
  NormalList.bracket_correct _ _ _ c.action_faithful List.mem_finRange
    c.generated l l

def nonab (j : Fin (length c)) (h : ¬ Dispatch.comm c j) (l : List c.group) : List c.group :=
  Row.corrected (c := Dispatch.low c j) (Dispatch.product c j h) l

def alter (j : Fin (length c)) (l : List c.group) : List c.group :=
  if h : comm c j then commList c l ++ gens c j
  else nonab c j h l

def lower (j : Fin (length c)) (l : List c.group) : List c.group :=
  (QuotientChief.frame c).domain.reduce (alter c j l)

theorem lower_short (j : Fin (length c)) (l : List c.group) :
    (lower c j l).length ≤ m ^ 2 := reduced_short c _

theorem lower_eq (j : Fin (length c)) (l : List c.group)
    (M : Subgroup c.group) [mn : M.Normal] (perfect : Group.IsPerfect (sectionGroup c.denominator M))
    (disj : M ⊓ high c j ≤ c.denominator)
    (eq : listGroup l = M ⊔ high c j) :
    listGroup (lower c j l) = M ⊔ (stage c j).group := by
  have jn : (high c j).Normal := (stage c (j.val+1)).normal
  have bn : (stage c j).group.Normal := (stage c j).normal
  have comp : listGroup (lower c j l) = listGroup (alter c j l) :=
    (QuotientChief.frame c).domain.reduce_eq (alter c j l)
  rw [comp,alter]
  by_cases h : Dispatch.comm c j
  · rw [dite_eq_left h]
    have ln : (listGroup l).Normal := eq.symm ▸ (inferInstance : (M ⊔ high c j).Normal)
    rw [listGroup_append,commList_eq,generated,eq]
    exact @derived c.group _ c.denominator M (high c j) (stage c j).group c.normal mn
      jn bn perfect (bottom_le c j) h
  · rw [dite_eq_right h]
    exact @Row.exact_step m (Dispatch.low c j) (Dispatch.product c j h) M mn
      (disj.trans (bottom_le c j)) l eq

end GI.LogSquared.MinimalRAM
end
