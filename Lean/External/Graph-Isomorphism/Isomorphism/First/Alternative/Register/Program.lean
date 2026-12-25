module

public import Isomorphism.First.Alternative.Register.Return

@[expose] public section

/-!
# A standalone finite program for the full vector of registers

The local and external bounds are fourth powers of the actual packet
length. No term in the program depends on the mathematical frame or
the number of coordinates.
-/

namespace GI.RAM.FrameTable

def program := Program.seq prepare (.seq scan (.seq deliver erase))

private theorem same_state {s t : State} (hr : ∀ i, s.reg i = t.reg i) (hm : s.mem = t.mem) :
    s = t := by
  cases s
  cases t
  exact congr (congrArg State.mk (funext hr)) hm

variable {n m : ℕ} (o : Fin n → Fin m) (ps rs : List (Window.Table n))
    (l : Fin m → List (Window.Table n × Window.Table n))

theorem cleaned (s : State) (hs : ready s) :
    let t := ((loaded o ps rs s).set 17 []).set 19 (firstWords l m le_rfl)
    let u := ((t.set 1 (vector l)).set 15 []).set 19 []
    ((u.set 8 []).set 11 []).set 16 [] = (s.set 0 []).set 1 (vector l) := by
  refine same_state ?_ ?mem
  case mem => rfl
  intro i
  simp only [loaded,State.set]
  split_ifs <;> first | rfl | exact (hs i (by omega) (by omega)).symm | omega

theorem runtime {N x y r : ℕ} (hn : n+1 ≤ N) (hm : m+1 ≤ N)
    (hx : x ≤ N) (hy : y ≤ N) (hr : r ≤ 4*N^4) :
    1 + 80*N + (1 + ((596*N^3+1)*m+1) +
      (1 + (10*r + 5*m + 7) + (2*x + 2*n + 2*y + 5))) ≤ 800*N^4 := by
  have h₁ := Nat.le_self_pow (by decide : 4 ≠ 0) N
  have h₂ := Nat.mul_le_mul_left (596*N^3+1) (by omega : m ≤ N)
  rw [show (596*N^3+1)*N = 596*N^4 + N by ring] at h₂
  omega

variable (hg : ∀ a, Represents o a ps rs (l a))
include hg

theorem run (s : State) (hs : ready s) (hi : s.reg 0 = input o ps rs) :
    RunsTo program s ((s.set 0 []).set 1 (vector l)) (800*(input o ps rs).length^4) := by
  have h₁ := hs 1 (by decide) (by decide)
  have h₁₈ := hs 18 (by decide) (by decide)
  have h₁₉ := hs 19 (by decide) (by decide)
  have hp := prepare_run o ps rs s hs hi
  have hb := loaded_bank o ps rs s hs
  have hc := scan_run l m le_rfl hb (State.set_here ..) hg
  rw [show (loaded o ps rs s).reg 19 = [] from h₁₉,List.append_nil] at hc
  let t := ((loaded o ps rs s).set 17 []).set 19 (firstWords l m le_rfl)
  have he := deliver_run l t h₁ (by simp [t,loaded]) h₁₈ (State.set_here ..)
  have hf := erase_run (((t.set 1 (vector l)).set 15 []).set 19 [])
    (owners o) (ones n) (packet ps rs) (by simp [t,loaded]) (by simp [t,loaded])
    (by simp [t,loaded])
  have hr := hp.seq (hc.seq (he.seq hf))
  rw [ones_length, cleaned o ps rs l s hs] at hr
  exact hr.mono (runtime hb.domain hb.slots hb.width hb.length (words_length l hb hg))

theorem external :
    RunsIn program (input o ps rs) (vector l) (806*(input o ps rs).length^4) := by
  let s := State.initial (input o ps rs)
  have hs : ready s := fun i hi _ => by simp [s,State.initial,show i ≠ 0 by omega]
  have hb := loaded_bank o ps rs s hs
  have hz := vector_length l hb hg
  have hi := Nat.le_self_pow (by decide : 4 ≠ 0) (input o ps rs).length
  exact (run o ps rs l hg s hs rfl).application (State.set_here ..) (by omega)

end GI.RAM.FrameTable
