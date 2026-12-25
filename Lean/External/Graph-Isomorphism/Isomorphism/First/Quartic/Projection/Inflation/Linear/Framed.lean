module

public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Flow

@[expose] public section

/-!
# A saved prefix for a single-word subroutine

One private register holds the caller's frame during the subroutine.
The transfer time depends only on the length of this frame.
-/

namespace GI.RAM.QuarticProjection.Inflation.Linear.Flow

open Formula

variable {α : Type} {k : ℕ} {d C : α → ℕ} {x y : α → Bits}

theorem reserve {s : State} (hs : Clean k s) (w : Bits) : Clean (k+1) (s.set (33+k) w) :=
  fun j hj => (s.set_other (by omega : j ≠ 33+k) _).trans (hs j (by omega))

theorem take {s : State} (hs : Clean k s) (w x : Bits) :
    RunsTo (Driver.restore (33+k) 0 1) (s.set 0 (Driver.frame w ++ x))
      ((s.set (33+k) w).set 0 x) (16*w.length+7) := by
  have h := Driver.restore_exec (s.set 0 (Driver.frame w ++ x))
    (show 33+k ≠ 0 by omega) (show 33+k ≠ 1 by omega) (by decide) w x
    ((s.set_other (by omega : 33+k ≠ 0) _).trans (hs _ (.inr le_rfl)))
    ((s.set_other (by decide : 1 ≠ 0) _).trans (hs _ (.inl (by decide)))) (State.set_here ..)
  rw [State.swap_set _ (show 0 ≠ 33+k by omega),State.set_set] at h
  exact h.within

theorem put {s : State} (hs : Clean k s) (w x : Bits) :
    RunsTo (.seq (Driver.save (33+k) 0 1) (.op (.pop 0))) ((s.set (33+k) w).set 0 x)
      (s.set 0 (Driver.frame w ++ x)) (17*w.length+11) := by
  have h := Driver.save_exec ((s.set (33+k) w).set 0 x)
    (show 33+k ≠ 0 by omega) (show 33+k ≠ 1 by omega) (by decide) w
    (by simp (disch := omega)) (by
      rw [State.set_other _ (by decide : 1 ≠ 0),State.set_other _ (by omega : 1 ≠ 33+k)]
      exact hs _ (.inl (by decide)))
  rw [State.set_here,State.swap_set _ (show 0 ≠ 33+k by omega),State.set_set,
    State.set_set,State.set_eq _ (hs _ (.inr le_rfl))] at h
  exact (h.within.seq (pop s true _)).mono (by omega)

theorem framed (h : Flow (k+1) d C x y) (w : α → Bits) :
    Flow k d C (fun a => Driver.frame (w a) ++ x a) (fun a => Driver.frame (w a) ++ y a) := by
  obtain ⟨p,f,hf,h⟩ := h
  refine ⟨.seq (Driver.restore (33+k) 0 1) (.seq p (.seq (Driver.save (33+k) 0 1) (.op (.pop 0)))),
    _,(hf.add ((Poly.const 33).mul Poly.input)).add (Poly.const 20),?_⟩
  intro a n hn hx s hd hs
  rw [List.length_append,Driver.frame_length] at hx
  have r := h a n hn (by omega) _ ((s.set_other (by omega : 26 ≠ 33+k) _).trans hd)
    (reserve hs (w a))
  exact ((take hs (w a) (x a)).seq (r.seq (put hs (w a) (y a)))).mono (by omega)

end GI.RAM.QuarticProjection.Inflation.Linear.Flow
