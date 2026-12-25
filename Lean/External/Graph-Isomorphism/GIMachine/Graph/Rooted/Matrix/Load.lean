module

public import GIMachine.Graph.Rooted.Matrix.Write
public import GIMachine.Graph.Controller.Anchors

@[expose] public section

/-!
# Preparing both adjacency words for one rooted trial

Registers 34 and 35 hold the left and right adjacency matrices.
The trial roots, saved data, degree and all other registers are preserved.
The cleanup routine also works when the caller has changed other data.
-/

namespace GI.RAM.GraphControl.Rooted

open Gate

variable {n deg table len : ℕ} {r t u : Rows n} {G H : SimpleGraph (Fin n)}

def loadMatrix : Program := .seq (writeMatrix 14 34) (writeMatrix 15 35)

def dropMatrix : Program := .seq (clear 35) (clear 34)

theorem loadMatrix_bound (n : ℕ) :
    1 + feeMatrix n (extent n) + feeMatrix n (extent n) ≤ 1024*(n+2)^6 := by
  unfold feeMatrix tableFee adjacencyCost containsCost allCost fieldFee extent
  ring_nf
  omega

theorem load_pair {s : State} (hr : Presents r G) (ht : Presents t H)
    (hl : RowsAt s 14 r (extent n)) (hu : RowsAt s 15 t (extent n))
    (h₁₀ : s.reg 10 = []) (h₃₄ : s.reg 34 = []) (h₃₅ : s.reg 35 = []) :
    RunsTo loadMatrix s ((s.set 34 (matrix G)).set 35 (matrix H)) (1024*(n+2)^6) := by
  have first := writeMatrix_run hl hr (dst := 34) (by decide) h₁₀
  rw [h₃₄,List.append_nil] at first
  have next := hu.set (i := 34) (by decide) (matrix G)
  have second := writeMatrix_run next ht (dst := 35) (by decide) (by simp [h₁₀])
  rw [State.set_other _ (by decide : 35 ≠ 34),h₃₅,List.append_nil] at second
  exact (first.seq second).mono (loadMatrix_bound n)

private theorem ready (hd : 40 ≤ deg) (h : RowsAt (loaded deg r t) table u len)
    (saved : Bits) (a b : Fin n) :
    RowsAt ((((anchored deg r t).set 30 saved).set 9 (ones (a.val+1))).set 3
      (ones (b.val+1))) table u len := by
  have area := profiled_area (tables_area (by omega) h)
  exact ((((area.toRowsAt.set (i := 28) (by decide) _).set (i := 29) (by decide) _).set
    (i := 30) (by decide) _).set (i := 9) (by decide) _).set (i := 3) (by decide) _

theorem loadMatrix_run (hd : 40 ≤ deg) (hr : Presents r G) (ht : Presents t H)
    (saved : Bits) (a b : Fin n) :
    let s := (((anchored deg r t).set 30 saved).set 9 (ones (a.val+1))).set 3 (ones (b.val+1))
    RunsTo loadMatrix s ((s.set 34 (matrix G)).set 35 (matrix H)) (1024*(n+2)^6) := by
  intro s
  refine load_pair hr ht
    (ready hd (loaded_left (by omega) hr ht) saved a b)
    (ready hd (loaded_right (by omega) hr ht) saved a b) ?_ ?_ ?_
  all_goals
    simp [s,anchored,profiled,withProfile,tables,loaded,State.initial,
      show 10 ≠ deg by omega,show 34 ≠ deg by omega,show 35 ≠ deg by omega]

theorem dropMatrix_run (s : State) (h₃₄ : s.reg 34 = []) (h₃₅ : s.reg 35 = [])
    (G H : SimpleGraph (Fin n)) :
    RunsTo dropMatrix ((s.set 34 (matrix G)).set 35 (matrix H)) s (16*(n+2)^2) := by
  have first := clear_exec _ 35 (matrix H) (State.set_here (s.set 34 (matrix G)) 35 _)
  have free : (s.set 34 (matrix G)).reg 35 = [] := by simp [h₃₅]
  rw [State.set_set,State.set_eq _ free] at first
  have second := clear_exec _ 34 (matrix G) (State.set_here s 34 _)
  rw [State.set_set,s.set_eq h₃₄] at second
  apply (first.seq second).within.mono
  have hl := matrix_length G
  have hr := matrix_length H
  ring_nf at hl hr ⊢
  omega

end GI.RAM.GraphControl.Rooted
