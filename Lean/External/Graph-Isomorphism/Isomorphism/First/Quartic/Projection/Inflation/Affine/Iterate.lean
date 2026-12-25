module

public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Iterate
public import GIMachine.First.Quartic.Projection.Inflation.Walk.Engine

@[expose] public section

/-!
# Iterating with an external bound on the saved state

Only the number of transitions is read by the program. The polynomial
bound on the intermediate words is used solely to price the calls.
In particular a stack of partially processed frames need not disclose
the maximum size reached during the loop.
-/

namespace GI.RAM.QuarticProjection.Inflation.Linear.Flow

open Formula First.Restrict

variable {k : ℕ} {α : Type} {d C N : α → ℕ} {w : α → ℕ → Bits}

theorem iterateCapFin (b : ℕ) (hn : Num (single fun a => w a 0) N)
    (hw : ∀ a i, i ≤ N a → (w a i).length ≤ (C a)^b)
    (body : Flow (k+1) (fun z : Σ a, Fin (N a) => d z.1) (fun z => C z.1)
      (fun z => w z.1 z.2.val) (fun z => w z.1 (z.2.val+1))) :
    Flow k d C (fun a => w a 0) (fun a => w a (N a)) := by
  let L := layout k (fun a => w a 0)
  obtain ⟨counter,f,hf,init⟩ := hn.ones.temp L
  obtain ⟨code,g,hg,run⟩ := body
  have width := Poly.input.add (Walk.pow_poly b)
  have unit := (hg.comp width).add (Poly.const 3)
  refine ⟨.seq counter (repeatCode k code),_,((Poly.const 1).add hf).add
    ((hf.mul unit).add (Poly.const 1)),?_⟩
  intro a n hc hx s hd hs
  have ready : Ready L (s.set 0 (w a 0)) a n := by
    refine ⟨fun _ => State.set_here ..,fun _ => hx,?_⟩
    intro j hj
    change 33+k ≤ j at hj
    exact (s.set_other (by omega : j ≠ 0) _).trans (hs j (.inr hj))
  obtain ⟨h,r⟩ := init _ a n ready
  rw [ones_length] at r
  have step (i : ℕ) (hi : i < N a) (u : ℕ) :
      RunsTo code ((s.set (33+k) (ones u)).set 0 (w a i))
        ((s.set (33+k) (ones u)).set 0 (w a (i+1))) (g (n+n^b)) :=
    run ⟨a,⟨i,hi⟩⟩ (n+n^b) (hc.trans (Nat.le_add_right _ _))
      ((hw a i hi.le).trans ((Nat.pow_le_pow_left hc _).trans (Nat.le_add_left _ _))) _
      ((s.set_other (by omega : 26 ≠ 33+k) _).trans hd) (reserve hs _)
  change RunsTo counter _ ((s.set 0 (w a 0)).set (33+k) (ones (N a))) _ at h
  rw [State.swap_set _ (show 0 ≠ 33+k by omega)] at h
  have done := repeat_run hs step (N a) 0 (by omega)
  exact (h.seq done).mono (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ r) _) _)

theorem iterateCap (b : ℕ) (hn : Num (single fun a => w a 0) N)
    (hw : ∀ a i, i ≤ N a → (w a i).length ≤ (C a)^b)
    (body : Flow (k+1) (fun z : α × ℕ => d z.1) (fun z => C z.1)
      (fun z => w z.1 z.2) (fun z => w z.1 (z.2+1))) :
    Flow k d C (fun a => w a 0) (fun a => w a (N a)) :=
  iterateCapFin b hn hw (body.pull fun z : Σ a, Fin (N a) => (z.1,z.2.val))

end GI.RAM.QuarticProjection.Inflation.Linear.Flow
