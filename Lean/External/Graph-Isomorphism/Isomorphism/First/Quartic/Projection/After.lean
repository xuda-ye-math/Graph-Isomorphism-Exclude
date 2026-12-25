module

public import Isomorphism.First.Quartic.Projection.Compare

@[expose] public section

/-!
# Returning a scanned result or calling a residual solver

The listing and the two relative-index searches are shared by the
ordinary and the general projection. In all branches the scanned
allowance is covered by the original numerical charge.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful ShortRead.Second

variable {i d N : ℕ} {t : TopQuestion d}

def comparison (e : ℕ) (h : NeedsLayers i N t)
    (next : BeyondLayers i N t → t.Reply × ℕ) : t.Reply × ℕ :=
  let B := projectedCap d N
  if ho : t.J.order ≤ B then (t.listed, SmallWork.full B e t.visits)
  else match hs : t.scan B with
    | some r => (r, SmallWork.scan B e)
    | none =>
      let hi : B < Relative.smaller t.left t.right :=
        Nat.lt_of_not_ge (fun hl => by
          have h := (t.scan_iff B).mpr hl
          rw [hs] at h
          contradiction)
      let z := next ⟨h, lt_of_not_ge ho, hi⟩
      (z.1, SmallWork.scan B e + z.2)

theorem scan_lower (e : ℕ) {B : ℕ} (h : 0 < B) : B ≤ SmallWork.scan B e := by
  unfold SmallWork.scan GI.Tables.Bounded.reserve GI.Tables.Bounded.scan
  exact ((Nat.le_self_pow (by decide : 2 ≠ 0) B).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity)))

theorem comparison_lower (e : ℕ) (h : NeedsLayers i N t)
    (next : BeyondLayers i N t → t.Reply × ℕ) :
    projectedCap d N ≤ (comparison e h next).2 := by
  have hp := (by decide : 0 < 16).trans_le (t.min_measure.trans (t.size_cap h.1.1))
  dsimp only [comparison]
  split
  · exact (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans
      ((scan_lower e (Nat.pow_pos hp)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  split
  · exact scan_lower e hp
  exact (scan_lower e hp).trans (Nat.le_add_right _ _)

def forward (q : Program) : Program :=
  .branch (.top 0) (.seq (.op (.pop 0)) q) (.op (.pop 0))

theorem forward_result (q : Program) (s : State) (w : Bits) :
    RunsTo (forward q) (s.set 0 (false :: w)) (s.set 0 w) 2 :=
  RunsTo.choose_no (by simp [Test.eval]) (pop s false w)

theorem forward_next (q : Program) (s : State) (w : Bits) {s' : State} {m : ℕ}
    (run : RunsTo q (s.set 0 w) s' m) :
    RunsTo (forward q) (s.set 0 (true :: w)) s' (3 + m) :=
  RunsTo.choose_yes (by simp [Test.eval]) ((pop s true w).seq run) |>.mono (by omega)

theorem forward_run (e : ℕ) (h : NeedsLayers i N t)
    (next : BeyondLayers i N t → t.Reply × ℕ) (s : State) (q : Program) (A b : ℕ)
    (run : ∀ v, let z := next v
      RunsTo q (s.set 0 (capped N t)) (s.set 0 (answer t z.1))
        (A * (projectedCap d N + 2 + d + z.2)^b)) :
    let z := comparison e h next
    RunsTo (forward q) (s.set 0 (compared N t)) (s.set 0 (answer t z.1))
      (3 + A * (N+2+d+z.2)^b) := by
  dsimp only [comparison]
  split
  · rename_i ho
    rw [compared, ite_eq_left ho]
    exact (forward_result _ _ _).mono (by omega)
  rename_i ho
  rw [compared, ite_eq_right ho]
  split
  · rename_i r hs
    simp only [scanned, hs]
    exact (forward_result _ _ _).mono (by omega)
  rename_i hs
  simp only [scanned, hs]
  apply forward_next
  have hp := (by decide : 0 < 16).trans_le (t.min_measure.trans (t.size_cap h.1.1))
  have lo := scan_lower e hp
  have hh : BeyondLayers i N t := ⟨h,lt_of_not_ge ho,
    Nat.lt_of_not_ge (fun hl => by
      have u := (t.scan_iff (projectedCap d N)).mpr hl
      rw [hs] at u
      contradiction)⟩
  exact (run hh).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

end GI.RAM.QuarticProjection
