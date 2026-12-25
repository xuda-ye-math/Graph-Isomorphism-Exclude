module

public import GIMachine.Graph.Rooted.Matrix.Data
public import GIMachine.Graph.Controller.Grow

@[expose] public section

/-!
# Row-major tabulation of the original adjacency relation

The outer and inner loops use registers 2 and 10. The trial roots in
registers 9 and 3 remain visible throughout both sweeps. The adjacency
gate accepts an arbitrary suffix following the read-only row data.
-/

namespace GI.RAM.GraphControl.Rooted

open Gate

variable {s : State} {n table dst len fee : ℕ} {r : Rows n} {G : SimpleGraph (Fin n)}

def emit (g : Gate) (dst : ℕ) : Program :=
  g (.seq (.op (.push dst false)) (.op (.push dst true))) (.op (.push dst false))

theorem emit_run {g : Gate} {b : Bool} {P : Prop}
    (h : Holds g s b fee) (hp : b = true ↔ P) (dst : ℕ) :
    RunsTo (emit g dst) s (s.set dst (Codec.nat.put (GI.Graph.bit P) ++ s.reg dst))
      (fee+3) := by
  apply h
  cases b with
  | false =>
    have hn : ¬ P := fun p => Bool.false_ne_true (hp.mpr p)
    rw [GI.Graph.bit,ite_eq_right hn]
    exact (Executes.op s (.push dst false)).within.mono (by simp [Op.cost])
  | true =>
    rw [GI.Graph.bit,ite_eq_left (hp.mp rfl)]
    have op := (Executes.op s (.push dst false)).seq
      (Executes.op _ (.push dst true))
    simp only [Op.apply,Op.cost,State.set_here,State.set_set] at op
    exact op.within

def writeCell (table dst : ℕ) := emit (adjacent table 2 10) dst
def writeRow (table dst : ℕ) := tabulate 7 10 6 (writeCell table dst)
def writeMatrix (table dst : ℕ) := tabulate 7 2 6 (writeRow table dst)

def feeMatrix (n len : ℕ) := tableFee n (tableFee n (adjacencyCost n len + 3))

theorem writeCell_run (h : RowsAt s table r len) (hr : Presents r G)
    (hd : 17 ≤ dst) (i : Fin n) :
    Writes (s.set 2 (ones (i.val+1))) 10 dst (writeCell table dst)
      (fun j : Fin n => Codec.nat.put (GI.Graph.bit (G.Adj i j))) (adjacencyCost n len+3) := by
  intro j tail
  let u := ((s.set dst tail).set 2 (ones (i.val+1))).set 10 (ones (j.val+1))
  have ready := h.set (i := dst) (by omega) tail
  have hs : Space u := (ready.toSpace.set (i := 2) (by decide) _).set (i := 10) (by decide) _
  obtain ⟨rest,stored⟩ := ready.stored
  have ht := h.address
  have hu : u.reg table = (s.set dst tail).reg table := by
    simp only [u,State.set_other _ (show table ≠ 10 by omega),
      State.set_other _ (show table ≠ 2 by omega)]
  have adj := adjacent_spec (len := len) hs ht (key := 2) (target := 10) (x := i) (y := j)
    (by decide) (by decide) (by simp [u]) rfl rest (hu.trans stored)
    (by rw [hu]; exact ready.limit) (h.bounded i)
  have ok := emit_run adj (P := G.Adj i j) (by simp [(hr i).2 j]) dst
  rw [show u.reg dst = tail by simp [u, show dst ≠ 10 by omega,show dst ≠ 2 by omega]] at ok
  unfold u at ok
  rw [State.swap_set _ (show 10 ≠ dst by omega),State.swap_set _ (show 2 ≠ dst by omega),
    State.set_set] at ok
  simpa only [writeCell,State.swap_set _ (show 2 ≠ dst by omega)] using ok

theorem writeRow_run (h : RowsAt s table r len) (hr : Presents r G)
    (hd : 17 ≤ dst) (ht : s.reg 10 = []) :
    Writes s 2 dst (writeRow table dst)
      (fun i : Fin n => (List.ofFn fun j : Fin n => Codec.nat.put (GI.Graph.bit (G.Adj i j))).flatten)
      (tableFee n (adjacencyCost n len+3)) := by
  intro i tail
  have ready := h.set (i := dst) (by omega) tail
  have row := tabulate_run (writeCell_run ready hr hd i) (count := 7) (scratch := 6)
    (by simp [ready.order]) (by simp [show 10 ≠ dst by omega,ht])
    (by simp [ready.spare]) (by decide) (by decide) (by decide) (by omega)
  rw [State.set_other _ (show dst ≠ 2 by omega),State.set_here,
    State.swap_set _ (show 2 ≠ dst by omega),State.set_set] at row
  exact row

theorem writeMatrix_run (h : RowsAt s table r len) (hr : Presents r G)
    (hd : 17 ≤ dst) (ht : s.reg 10 = []) :
    RunsTo (writeMatrix table dst) s (s.set dst (matrix G ++ s.reg dst)) (feeMatrix n len) :=
  tabulate_run (writeRow_run h hr hd ht) h.order h.inner h.spare
    (by decide) (by decide) (by decide) (by omega)

end GI.RAM.GraphControl.Rooted
