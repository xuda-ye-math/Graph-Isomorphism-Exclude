module

public import GIReduce.Table.Fixed.Chain
public import GIMachine.First.Image.Capped

@[expose] public section

/-!
# Input data for a lifted chief factor

A job retains the abstract groups for the specification. The machine
sees only paired permutation columns. Both endpoints and the ambient
generators use the same numbered faithful action.
-/

namespace GI.RAM.First.Affine.Transversal

open GI.Faithful GI.Tables

structure Job where
  G : Type
  H : Type
  [groupG : Group G]
  [groupH : Group H]
  d : ℕ
  s : ℕ
  n : ℕ
  R : Numbered d s G
  S : Fixed.Scope R H
  B : Subgroup H
  U : Subgroup H
  [normalB : B.Normal]
  [normalU : U.Normal]
  A : Fixed.Factor s B U
  ρ : RightAction H (Fin n)
  c : Cells H n
  bound : ℕ
  cap : (A.lifts S).reps.length ≤ bound

attribute [instance] Job.groupG Job.groupH Job.normalB Job.normalU

namespace Job

variable (z : Job)

abbrev v := z.S.base.action
abbrev col := z.v.prod z.ρ.toPerm
abbrev L := z.A.lifts z.S
abbrev p := z.A.orbits z.ρ
abbrev reps := z.L.reps
abbrev gens := z.S.base.gens
abbrev conj :=
  letI := z.A.membership z.S
  z.L.action

end Job

open Formula

variable {α : Type} (Γ : Context α) (z : α → Job)

abbrev Columns (l : ∀ a, List (z a).H) :=
  Scan.Batch Γ (fun a => (l a).map (z a).col)

abbrev TablesOf (l : ∀ a, List (z a).H) :=
  Image.PermList Γ (fun a => (l a).map (z a).v)

structure Data : Prop where
  size : Num Γ (fun a => (z a).s)
  rows : Num Γ (fun a => (z a).n)
  limit : Num Γ (fun a => (z a).bound)
  low : Columns Γ z (fun a => (z a).A.lower)
  high : Columns Γ z (fun a => (z a).A.upper)
  ambient : Columns Γ z (fun a => (z a).gens)

end GI.RAM.First.Affine.Transversal
