module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Denominator
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Board
public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Prepare

@[expose] public section

/-!
# The exact row test and prepared boards on chart inputs

The full kernel generators retain their order in the restricted
domain. Starting from the literal restriction denominator, the RAM
can therefore choose the same chief step and recover the same list
of projection kernels as the preliminary controller.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service

variable {α β : Type} {Γ : Context α} {X : α → Query}


open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Abelian.Heavy.Compute.Central

def Query.onKernel (q : Query) [DecidableEq q.H] (h : q.MaskSpec) : Atom.View where
  G := q.C.top.ker
  X := Fin q.n
  D := q.C.view.restrict q.C.top.ker
  n := q.n
  e := Equiv.refl _
  order := by
    change q.C.view.points.map (Equiv.refl _) = _
    simp [h.order]

namespace Data

variable [∀ a, DecidableEq (X a).H] (h : Data Γ X) (hs : ∀ a, (X a).MaskSpec)

include h hs

theorem row_test (i : ∀ a, (X a).I) (hi : Num Γ (fun a => (X a).code (i a))) :
    Num Γ (fun a => bit (((X a).C.test (i a)).isSome = true)) := by
  let v := fun a => (X a).onKernel (hs a)
  let s := fun a => (X a).C.kernel
  let t := fun a => (X a).C.denominator (i a)
  let hg := fun a => (X a).C.kernel_generated
  let A := fun a => GI.Abelian.Heavy.Compute.base (v a).D (s a) (hg a) (t a)
  have ha := Heavy.base v s hg h.degree h.kernel t (h.denominator hs i hi)
  apply (Heavy.decided v s hg h.degree h.kernel A ha).congr
  intro a
  rw [Cover.Chart.test,GI.Abelian.Heavy.Compute.lists,Option.isSome_map]
  rfl

theorem selected : Num Γ (fun a => bit ((X a).C.selected = true)) := by
  let n := fun a => (X a).C.rows.length
  let f := fun a i => ((X a).C.test i).isSome
  let P := fun a (i : Fin (n a)) => f a ((X a).C.rows.get i) = true
  have ht := (h.liftFin n).row_test (fun z => hs z.1)
    (fun z => (X z.1).C.rows.get z.2) h.row_index
  apply (bit_not (noneFin h.rowCount (p := P) ht)).congr
  intro a
  rw [Cover.Chart.selected,List.any_eq_true]
  apply congrArg bit
  apply propext
  rw [not_forall]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,List.get_mem _ j,not_not.mp hj⟩
  rintro ⟨x,hx,hx'⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
  exact ⟨j,not_not.mpr hx'⟩

theorem prepared (i : ∀ a, (X a).I) (hi : Num Γ (fun a => (X a).code (i a)))
    (F : ∀ a, Board (X a).C.top.ker (Fin (X a).n))
    (hF : ∀ a, (X a).C.prepareRow (i a) = some (F a)) :
    Heavy.Prepared Γ (fun a => (X a).onKernel (hs a)) F :=
  Heavy.prepare_board (fun a => (X a).onKernel (hs a)) (fun a => (X a).C.kernel)
    (fun a => (X a).C.kernel_generated) h.degree h.kernel
    (fun a => (X a).C.denominator (i a)) (h.denominator hs i hi) F hF

end Data
end GI.Quartic.Large.Linear.Jobs.ChartRAM

