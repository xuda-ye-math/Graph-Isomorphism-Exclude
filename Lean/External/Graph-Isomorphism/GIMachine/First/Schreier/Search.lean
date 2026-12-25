module

public import GIMachine.First.Orbit.Pair

@[expose] public section

/-!
# Searching a paired transversal

A left-to-right scan keeps the first column taking the given row to
the requested image. The proof applies to arbitrary column lists, even
when the images repeat or no matching column exists.
-/

namespace GI.RAM.First.Schreier

open Window GraphIso GraphIso.Cost GraphIso.Programs

variable {var : Ty → Type}

def test (i j : var .nat) (z : var (.option Column)) (g : var Column) :
    Code var (.option Column) :=
  .caseOption z
    (.bind (Orbit.image i g) fun y =>
     .bind (.op2 .natEq y j) fun b =>
     .ite b (.op1 .some g) (.ret z))
    (fun _ => .ret z)

def search (i j : var .nat) (rs : var Columns) : Code var (.option Column) :=
  .bind (.op0 .none) fun z => .foldList rs z (test i j)

theorem search_wf {v w : Ty → Type} {Γ : WfCtx v w}
    {i₁ j₁ : v .nat} {i₂ j₂ : w .nat} {r₁ : v Columns} {r₂ : w Columns}
    (hi : ⟨.nat,i₁,i₂⟩ ∈ Γ) (hj : ⟨.nat,j₁,j₂⟩ ∈ Γ) (hr : ⟨Columns,r₁,r₂⟩ ∈ Γ) :
    Prog.Wf true Γ (search i₁ j₁ r₁) (search i₂ j₂ r₂) := by
  unfold search test Orbit.image
  prog_wf

variable {p x : ℕ}

theorem eq_test (y j : Fin x) : (y.val == j.val) = decide (y = j) := by
  apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff]

theorem locked (i j : Fin x) (rs : List (Table p × Table x)) (g : Table p × Table x) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (.foldList (a := Column) (b := .option Column)
        (columns rs) (some (column g)) (test i.val j.val))
      (some (column g)) (8*rs.length) := by
  induction rs with
  | nil => rw [List.length_nil,Nat.mul_zero]; exact RunsWithin.foldList_nil
  | cons r rs ih =>
    have step : RunsWithin Ctx.empty (base.proc Ty.denote)
        (test i.val j.val (some (column g)) (column r)) (some (column g)) 1 :=
      by
        refine RunsWithin.caseOption_some (k := 0) ?_
        exact RunsWithin.ret _
    exact (RunsWithin.foldList_cons (a' := Column) (b' := .option Column)
      (f := test i.val j.val) step ih).mono (by rw [List.length_cons]; omega)

def hit (i j : Fin x) (rs : List (Table p × Table x)) :=
  rs.find? fun g => decide ((action p x).act i g = j)

theorem scan (i j : Fin x) (rs : List (Table p × Table x)) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (.foldList (a := Column) (b := .option Column)
        (columns rs) none (test i.val j.val))
      ((hit i j rs).map column) (8*rs.length) := by
  induction rs with
  | nil => rw [List.length_nil,Nat.mul_zero]; exact RunsWithin.foldList_nil
  | cons g rs ih =>
    have step : RunsWithin Ctx.empty (base.proc Ty.denote)
        (test i.val j.val none (column g))
        (if (action p x).act i g = j then some (column g) else none) 7 := by
      unfold test
      refine RunsWithin.caseOption_none (k := 6) ?_
      refine RunsWithin.bind_le (Orbit.image_run i g) ?_ (by exact le_rfl : 3 + 3 ≤ 6)
      refine RunsWithin.bind_le (RunsWithin.prim_le (eq_test _ _) le_rfl) ?_
        (by exact le_rfl : 1 + 2 ≤ 3)
      by_cases h : (action p x).act i g = j
      · rw [ite_eq_left h,decide_eq_true h]
        exact RunsWithin.ite_true (k := 1) (RunsWithin.prim_le rfl le_rfl)
      · rw [ite_eq_right h,decide_eq_false h]
        exact (RunsWithin.ite_false (RunsWithin.ret _)).mono (by decide)
    rw [List.length_cons,hit,List.find?_cons]
    by_cases h : (action p x).act i g = j
    · rw [ite_eq_left h] at step
      rw [decide_eq_true h]
      exact (RunsWithin.foldList_cons (a' := Column) (b' := .option Column)
        (f := test i.val j.val) step (locked i j rs g)).mono (by omega)
    · rw [ite_eq_right h] at step
      rw [decide_eq_false h]
      exact (RunsWithin.foldList_cons (a' := Column) (b' := .option Column)
        (f := test i.val j.val) step ih).mono (by omega)

theorem search_run (i j : Fin x) (rs : List (Table p × Table x)) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (search i.val j.val (columns rs))
      ((hit i j rs).map column) (1+8*rs.length) :=
  RunsWithin.bind (RunsWithin.prim _ _) (scan i j rs)

end GI.RAM.First.Schreier
