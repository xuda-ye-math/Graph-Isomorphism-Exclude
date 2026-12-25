module

public import Isomorphism.First.Quartic.Projection.Wide.Entry
public import GIReduce.Bound.Cyclic.Reduced

@[expose] public section

/-!
# Returning the ordinary answer through the affine sweep

The first register contains the ordinary answer, while the saved
question is read in place. The size of the former is bounded directly
by the cost of the ordinary program. Both inputs fit a single
polynomial in the original cap and the charged work.
-/

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful Formula ShortRead.Second

structure Trial where
  d : ℕ
  N : ℕ
  t : TopQuestion d
  h : t.measure ≤ N
  r : t.plain.Reply
  good : t.plain.Good r

def ports : Context Trial :=
  ⟨Bool,fun i x => if i then capped x.N x.t else answer x.t.plain x.r⟩

def output (x : Trial) := answer x.t (x.t.matched x.good.1).finish

def Sweep := Word ports output

theorem erase (k : ℕ) (s : State) (w y : Bits) (hc : Clean k s) :
    RunsTo (clear (33+k)) ((s.set (33+k) w).set 0 y) (s.set 0 y) (2*w.length+1) := by
  have r := clear_exec ((s.set (33+k) w).set 0 y) (33+k) w
    ((State.set_other _ (by omega : 33+k ≠ 0) _).trans (State.set_here ..))
  rw [State.swap_set (s.set (33+k) w) (by omega : 0 ≠ 33+k), State.set_set,
    s.set_eq (hc _ (.inr le_rfl))] at r
  exact r.within

theorem back (k : ℕ) (hw : Sweep) :
    ∃ (p : Program) (C b : ℕ), ∀ (x : Trial) (s : State) (m : ℕ),
      Clean k s → (capped x.N x.t).length ≤ m → (answer x.t.plain x.r).length ≤ m →
      RunsTo p ((s.set (33+k) (capped x.N x.t)).set 0 (answer x.t.plain x.r)) (s.set 0 (output x))
        (C*(m+1)^b) := by
  let reg := fun i : Bool => if i then 33+k else 0
  obtain ⟨p,_,⟨C,b,price⟩,run⟩ := Word.assign hw reg (dst := 0) (base := 33+(k+1))
    (by rintro (_|_) <;> simp [reg]) (by omega)
  refine ⟨.seq p (clear (33+k)),C+2,max b 1,?_⟩
  intro x s m hc ht hr
  let w := capped x.N x.t
  let y := answer x.t.plain x.r
  let u := s.set (33+k) w
  have r := run (u.set 0 y) x m (by
    rintro (_|_)
    · exact State.set_here ..
    · exact (u.set_other (by omega : 33+k ≠ 0) _).trans (State.set_here ..))
    (by rintro (_|_); exact hr; exact ht)
    (by rw [State.set_here]; exact hr)
    (fun j hj => (u.set_other (by omega : j ≠ 0) _).trans (reserved hc w j (.inr hj)))
  rw [State.set_set] at r
  have u₁ := (price m).trans (increase (show 0 < m+1 by omega) le_rfl (le_max_left b 1))
  have u₂ : m+1 ≤ (m+1)^(max b 1) := Nat.le_self_pow (by omega) _
  refine (r.seq (erase k s w (output x) hc)).mono ?_
  rw [Nat.add_mul]
  change w.length ≤ m at ht
  omega

end GI.RAM.QuarticProjection.Wide
