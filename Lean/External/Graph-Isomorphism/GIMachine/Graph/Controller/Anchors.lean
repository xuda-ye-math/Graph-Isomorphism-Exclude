module

public import GIMachine.Graph.Controller.Leaders
public import GIMachine.Graph.Controller.Profiles

@[expose] public section

/-!
# Complete anchor preprocessing

Registers 24 to 27 hold lengths and peaks for the left and right
graphs. Registers 28 and 29 hold the two masks of distinguished
vertices. All data refer to the original input labels.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Search

variable {n deg table len : ℕ} {r t u : Rows n} {G H : SimpleGraph (Fin n)}

def chooseRoots : Program := .seq (leaders 14 25 28) (leaders 15 27 29)
def prepareRoots : Program := .seq profiles chooseRoots

def anchored (deg : ℕ) (r t : Rows n) : State :=
  ((profiled deg r t).set 28 (List.ofFn (leader r))).set 29 (List.ofFn (leader t))

theorem profiled_area (h : Area (tables deg r t) table u len) :
    Area (profiled deg r t) table u len :=
  (((h.set (i := 24) (by omega) _).set (i := 25) (by omega) _).set (i := 26)
    (by omega) _).set (i := 27) (by omega) _

theorem profiled_empty (hd : 30 ≤ deg) {j : ℕ}
    (hj : j = 9 ∨ j = 10 ∨ j = 28 ∨ j = 29) :
    (profiled deg r t).reg j = [] := by
  simp [profiled,withProfile,tables,loaded,State.initial,show j ≠ 27 by omega,
    show j ≠ 26 by omega,show j ≠ 25 by omega,show j ≠ 24 by omega,
    show j ≠ 21 by omega,show j ≠ 20 by omega,show j ≠ 15 by omega,show j ≠ 14 by omega,
    show j ≠ 7 by omega,show j ≠ deg by omega]

theorem leaders_bound (n : ℕ) :
    1 + leadersFee n (extent n) + leadersFee n (extent n) ≤ 1024*(n+2)^8 := by
  unfold leadersFee isLeaderFee admissibleFee beforeFee rankFee vectorAccessFee leqFee vectorBound
    limit componentFee searchFee roundsFee initFee expandFee tableFee
    testFee predecessorFee adjacencyCost containsCost allCost fieldFee extent
  ring_nf
  omega

theorem chooseRoots_run (hd : 30 ≤ deg) (hr : Presents r G) (ht : Presents t H) :
    RunsTo chooseRoots (profiled deg r t) (anchored deg r t) (1024*(n+2)^8) := by
  have l := profiled_area (tables_area (deg := deg) (by omega) (loaded_left (by omega) hr ht))
  have first := leaders_run l (src := 25) (dst := 28) (by decide) (by decide) (by decide) rfl
    (profiled_empty hd (by decide)) (profiled_empty hd (by decide)) (profiled_empty hd (by decide))
  have v := profiled_area (tables_area (deg := deg) (by omega) (loaded_right (by omega) hr ht))
  have ready := v.set (i := 28) (by omega) (List.ofFn (leader r))
  have second := leaders_run ready (src := 27) (dst := 29) (by decide) (by decide) (by decide) rfl
    (by simp [profiled_empty (j := 9) hd (by decide)])
    (by simp [profiled_empty (j := 10) hd (by decide)])
    (by simp [profiled_empty (j := 29) hd (by decide)])
  exact (first.seq second).mono (leaders_bound n)

theorem prepareRoots_run (hd : 30 ≤ deg) (hr : Presents r G) (ht : Presents t H) :
    RunsTo prepareRoots (tables deg r t) (anchored deg r t) (3073*(n+2)^8) := by
  have run := (profiles_run (deg := deg) (by omega) hr ht).seq (chooseRoots_run hd hr ht)
  exact run.mono (by have := Nat.one_le_pow 8 (n+2) (by omega); omega)

end GI.RAM.GraphControl
