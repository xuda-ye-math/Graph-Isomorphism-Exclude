module

public import GIMachine.Quartic.Affine.Spectral.Input

@[expose] public section

/-!
# Executing the ordered spectral split from the input matrices

The probe table supports multiplication under arbitrary extensions
of the formula context. This is exactly the access required by the
Frobenius calculation and the subsequent scan of prime digits.
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral

open Formula Module GI.FiniteAlgebra Elimination

open GI.Vector.Coordinates.Decompose.Effective
open scoped IsMulCommutative

variable {α : Type} {Γ : Context α} {x : α → Problem}

namespace Input

variable (h : Input Γ x)
include h

theorem visible : Inspect.Visible Γ (fun i => (x i).c) := by
  refine ⟨h.field.prime,?_,h.generators,?_⟩
  · apply Word.congr (Table.constOne h.field h.size (fun i => (x i).ord))
    intro i
    exact ((x i).row_eq 1).symm
  intro β Δ e inc s t hs ht
  have left : Table Δ (fun z => (x (e z)).b) (fun z => (x (e z)).rs)
      (fun z => (s z).val) := hs.congr fun z => (x (e z)).row_eq (s z)
  have right : Table Δ (fun z => (x (e z)).b) (fun z => (x (e z)).rs)
      (fun z => (t z).val) := ht.congr fun z => (x (e z)).row_eq (t z)
  apply Word.congr (Table.mul (Γ := Δ) (A := fun z => (s z).val) (B := fun z => (t z).val)
    (h.field.weaken inc) (h.size.weaken inc) (fun z => (x (e z)).ord) left right)
  intro z
  exact ((x (e z)).row_eq (s z * t z)).symm

theorem projections : Word Γ (fun i => rows (x i).c.tests (x i).raw) :=
  h.visible.projections

theorem length : Num Γ (fun i => ((x i).split.run RowProgram.service).length) :=
  (Elimination.count h.projections).congr fun i => by rw [Problem.split_run,List.length_map]

variable {j : ∀ i, Fin ((x i).split.run RowProgram.service).length}
    (hj : Num Γ (fun i => (j i).val))
include hj

theorem projector : Table Γ (fun i => (x i).b) (fun i => (x i).rs)
    (fun i => ((x i).split.run RowProgram.service).get (j i)) := by
  let k := fun i => (⟨(j i).val,by
    exact lt_of_lt_of_eq (j i).isLt (by rw [Problem.split_run,List.length_map])⟩ : Fin (x i).raw.length)
  apply (row_at (Γ := Γ) (p := fun i => (x i).p) (V := fun i => (x i).A)
    (cs := fun i => (x i).c.tests) (xs := fun i => (x i).raw)
    h.visible.width h.projections (i := k) hj).congr
  intro i
  rw [Problem.row_eq]
  apply congrArg (encode (x i).b (x i).rs)
  have hk : (j i).val < (x i).raw.length := (k i).isLt
  have e := congrArg (fun l => l[(j i).val]?) (x i).split_run
  simp only [List.getElem?_eq_getElem (j i).isLt,List.getElem?_map,
    List.getElem?_eq_getElem hk,Option.map_some] at e
  exact (Option.some.inj e).symm

end Input
end GI.RAM.Quartic.Spectral

