module

public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Framed

@[expose] public section

/-!
# A counted loop with a protected register

The number of transitions and the largest encoded state are visible
from the initial word. Their formula costs provide the polynomial
majorants used by the loop. Intermediate transitions can themselves
invoke external subroutines.
-/

namespace GI.RAM.QuarticProjection.Inflation.Linear.Flow

open Formula First.Restrict

variable {k : ℕ} {s : State} {p : Program} {v : ℕ → Bits} {m fee : ℕ}

def repeatCode (k : ℕ) (p : Program) :=
  Program.loop (.nonempty (33+k)) (.seq (.op (.pop (33+k))) p)

theorem repeat_run (hs : Clean k s)
    (step : ∀ i, i < m → ∀ r, RunsTo p ((s.set (33+k) (ones r)).set 0 (v i))
      ((s.set (33+k) (ones r)).set 0 (v (i+1))) fee)
    (r i : ℕ) (hi : i+r = m) :
    RunsTo (repeatCode k p) ((s.set (33+k) (ones r)).set 0 (v i))
      (s.set 0 (v m)) (r*(fee+3)+1) := by
  have he := hs (33+k) (.inr le_rfl)
  have h : 0 ≠ 33+k := by omega
  induction r generalizing i with
  | zero =>
    rw [Nat.add_zero] at hi
    subst i
    rw [ones_zero,State.set_eq _ he,Nat.zero_mul]
    exact (Executes.loop_stop (by simp [Test.eval,he])).within
  | succ r ih =>
    have erase : Executes (.op (.pop (33+k))) ((s.set (33+k) (ones (r+1))).set 0 (v i))
        ((s.set (33+k) (ones r)).set 0 (v i)) 1 := by
      simpa [Op.apply,Op.cost,h.symm,ones_succ,State.swap_set _ h] using
        Executes.op ((s.set (33+k) (ones (r+1))).set 0 (v i)) (.pop (33+k))
    have go := RunsTo.loop_step (b := .nonempty (33+k)) (by simp [Test.eval,ones_succ])
      (erase.within.seq (step i (by omega) r)) (ih (i+1) (by omega))
    rw [Nat.succ_mul]
    exact go.mono (by omega)

variable {α : Type} {d C N W : α → ℕ} {w : α → ℕ → Bits}

def layout (k : ℕ) (x : α → Bits) : Layout (single x) :=
  ⟨fun _ => 0,1,33+k,fun _ => by omega,by omega,fun _ => by decide⟩

theorem iterate (hn : Num (single fun a => w a 0) N)
    (hb : Num (single fun a => w a 0) W)
    (small : ∀ a i, i ≤ N a → (w a i).length ≤ W a)
    (body : Flow (k+1) (fun z : α × ℕ => d z.1) (fun z => C z.1)
      (fun z => w z.1 z.2) (fun z => w z.1 (z.2+1))) :
    Flow k d C (fun a => w a 0) (fun a => w a (N a)) := by
  let L := layout k (fun a => w a 0)
  obtain ⟨counter,f,hf,init⟩ := hn.ones.temp L
  obtain ⟨_,g,hg,major⟩ := hb.ones.temp L
  obtain ⟨code,b,price,run⟩ := body
  let unit := (price.comp (Poly.input.add hg)).add (Poly.const 3)
  refine ⟨.seq counter (repeatCode k code),_,((Poly.const 1).add hf).add
    ((hf.mul unit).add (Poly.const 1)),?_⟩
  intro a n hc hx s hd hs
  have ready : Ready L (s.set 0 (w a 0)) a n := by
    refine ⟨fun _ => State.set_here ..,fun _ => hx,?_⟩
    intro j hj
    change 33+k ≤ j at hj
    exact (s.set_other (by omega : j ≠ 0) _).trans (hs j (.inr hj))
  obtain ⟨h,r⟩ := init _ a n ready
  have width := (major _ a n ready).2
  rw [ones_length] at r width
  have step (i : ℕ) (hi : i < N a) (u : ℕ) :
      RunsTo code ((s.set (33+k) (ones u)).set 0 (w a i))
        ((s.set (33+k) (ones u)).set 0 (w a (i+1))) (b (n+g n)) :=
    run (a,i) (n+g n) (hc.trans (Nat.le_add_right _ _))
      ((small a i hi.le).trans (width.trans (Nat.le_add_left _ _))) _
      ((s.set_other (by omega : 26 ≠ 33+k) _).trans hd) (reserve hs _)
  change RunsTo counter _ ((s.set 0 (w a 0)).set (33+k) (ones (N a))) _ at h
  rw [State.swap_set _ (show 0 ≠ 33+k by omega)] at h
  have done := repeat_run hs step (N a) 0 (by omega)
  exact (h.seq done).mono (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ r) _) _)

end GI.RAM.QuarticProjection.Inflation.Linear.Flow
