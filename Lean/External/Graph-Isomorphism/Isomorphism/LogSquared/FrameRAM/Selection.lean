module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Bounded.Scan
public import Isomorphism.LogSquared.FrameRAM.Tested

@[expose] public section

/-! # Scan a listed local subgroup for any prime, including trivial subgroups -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.Position GI.Position.Equalizer GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM
open GI.RAM.QuarticProjection.Listed

namespace LocalSylow

structure Input where
  H : Type
  [group : Group H]
  [finite : Fintype H]
  [dec : DecidableEq H]
  xs : List H
  all : ∀ x, x ∈ xs
  n : ℕ
  u : H →* Perm n
  faithful : Function.Injective u
  p : ℕ
  prime : p.Prime

namespace Input
attribute [instance] group finite dec
variable (a : Input)

abbrev size := Fintype.card a.H
def state (k : ℕ) := Selection.Scan.pgens a.p (a.xs.take k)
def trial (j : Fin a.xs.length) := a.xs.get j :: a.state j.val

theorem append (l r s : List a.H) :
    Selection.Scan.run (fun x => [x]) (Selection.Scan.power a.p) (l ++ r) s =
    Selection.Scan.run (fun x => [x]) (Selection.Scan.power a.p) r
      (Selection.Scan.run (fun x => [x]) (Selection.Scan.power a.p) l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => rw [List.cons_append,Selection.Scan.run,Selection.Scan.run,ih]

theorem step (j : Fin a.xs.length) :
    a.state (j.val+1) = if Selection.Scan.power a.p (a.trial j) then a.trial j
      else a.state j.val := by
  rw [state,Selection.Scan.pgens,List.take_succ_eq_append_getElem j.isLt,a.append]
  rfl

theorem bound (k : ℕ) : (a.state k).length ≤ a.xs.length :=
  (Selection.Scan.pgens_length _ _).trans (by rw [List.length_take];exact min_le_right _ _)

end Input

structure Readable (Γ : Formula.Context α) (a : α → Input) : Prop where
  degree : Num Γ (fun i => (a i).n)
  size : Num Γ (fun i => (a i).size)
  prime : Num Γ (fun i => (a i).p)
  source : PermList Γ (fun i => (a i).xs.map (a i).u)

end LocalSylow

end GI.LogSquared.FrameRAM
end
