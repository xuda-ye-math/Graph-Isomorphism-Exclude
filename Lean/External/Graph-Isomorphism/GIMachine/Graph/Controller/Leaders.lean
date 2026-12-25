module

public import GIMachine.Graph.Controller.Rank

@[expose] public section

/-!
# Tabulating the unique anchors

Each mask bit is tested against the other vertices of the same
component. The score vector and the graph are read-only.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Search

variable {n table len src dst : ℕ} {s : State} {r : Rows n}

def isLeader (table src : ℕ) : Gate :=
  around (component table) (clear 17) (all 7 3 6 (admissible src))

def isLeaderFee (n len : ℕ) := componentFee n len + allCost n (admissibleFee n) + (2*n+1) + 2

def leaders (table src dst : ℕ) : Program := tabulate 7 9 6 ((isLeader table src).bit dst)
def leadersFee (n len : ℕ) := tableFee n (isLeaderFee n len + 1)

theorem isLeader_spec (h : Area s table r len) (hs : 24 ≤ src)
    (v : s.reg src = (Codec.nat.vector n).put (score r)) (h₁₀ : s.reg 10 = [])
    (a : Fin n) (ha : s.reg 9 = ones (a.val+1)) :
    Holds (isLeader table src) s (leader r a) (isLeaderFee n len) := by
  have first := component_run h.toRowsAt a ha h.outer h.current h.future h.remaining
  let u := s.set 17 (List.ofFn (marks r a n))
  have hu : RowsAt u table r len := h.toRowsAt.set (i := 17) (by omega) _
  have tests (b : Fin n) : Holds (admissible src) (u.set 3 (ones (b.val+1)))
      (decide (acceptable r a b)) (admissibleFee n) := by
    have hb := hu.set (i := 3) (by omega) (ones (b.val+1))
    exact admissible_spec hb.toScratch hs
      (by simp [u,show src ≠ 3 by omega,show src ≠ 17 by omega,v]) (by simp [u,h₁₀])
      hb.inner a b (by simp [u,ha]) rfl rfl
  have scan := holds_all (acceptable r a) hu.order (i := 3) (by simp [u,h.outer]) hu.spare
    (by decide) (by decide) (by decide) tests
  have done := clear_exec u 17 (List.ofFn (marks r a n)) rfl
  rw [show u.set 17 [] = s by simp [u,s.set_eq h.current],List.length_ofFn] at done
  exact Holds.around first scan done.within

theorem leaders_run (h : Area s table r len) (hs : 24 ≤ src) (hd : 24 ≤ dst) (hne : src ≠ dst)
    (v : s.reg src = (Codec.nat.vector n).put (score r))
    (h₉ : s.reg 9 = []) (h₁₀ : s.reg 10 = []) (empty : s.reg dst = []) :
    RunsTo (leaders table src dst) s (s.set dst (List.ofFn (leader r))) (leadersFee n len) := by
  have tests (a : Fin n) (tail : Bits) :
      Holds (isLeader table src) ((s.set dst tail).set 9 (ones (a.val+1)))
        (leader r a) (isLeaderFee n len) := by
    have hc := (h.set (i := dst) (by omega) tail).set (i := 9) (by omega) (ones (a.val+1))
    exact isLeader_spec hc hs (by simp [show src ≠ 9 by omega,hne,v])
      (by simp [show 10 ≠ dst by omega,h₁₀]) a rfl
  have tab := mask_run _ tests h.order h₉ h.spare (by decide) (by decide) (by decide) (by omega)
  rw [empty,List.append_nil] at tab
  exact tab

end GI.RAM.GraphControl
