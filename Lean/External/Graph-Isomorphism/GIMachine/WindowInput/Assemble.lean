module

public import GIMachine.WindowInput.Group
public import GIMachine.WindowInput.Mask
public import GIMachine.WindowInput.Colours

@[expose] public section

/-!
# Assembling the request converter

All loops are bounded by fields present in the packet itself. Only
registers two through seventeen must be available as empty scratch space.
Neither the input tail nor the existing output contributes to the cost.
-/

namespace GI.RAM.WindowInput

open Window

def ready (s : State) := ∀ i, 2 ≤ i → i ≤ 17 → s.reg i = []

theorem ready.empty {s : State} (h : ready s) : emptyList s := by
  unfold emptyList emptyTable emptyDigits emptySearch
  repeat' first | exact h _ (by decide) (by decide) | constructor

def insertPrefix := Program.seq encodeMask encodeColours

def prefixBits (xs : Bits) := colourBits xs ++ (colourBits xs ++ maskBits xs.length)

theorem prefix_run (xs w : Bits) (s : State) (h : s.reg 0 = xs ++ w)
    (hd : emptyList s) (hc : s.reg 17 = ones xs.length) :
    RunsTo insertPrefix s (((s.set 0 w).set 17 []).set 1 (prefixBits xs ++ s.reg 1))
      (605*(xs.length+1)^3) := by
  have he := (encodeMask_run xs.length s hc hd.1.1 hd.1.2.1).seq
    (encodeColours_run xs w _ (by simp [h]) (by simp [hc]) (by simp [hd.2.1])
      (by simp [hd.2.2.2]))
  rw [State.set_here,State.swap_set _ (show 1 ≠ 0 by decide),
    State.swap_set _ (show 1 ≠ 17 by decide),State.set_set] at he
  rw [prefixBits,List.append_assoc,List.append_assoc]
  refine he.mono ?_
  ring_nf
  omega

def convert := Program.seq convertGroup insertPrefix

variable {n : ℕ} (ps : List (Table n)) (p : Table n) (xs : Bits)

def localBits :=
  Codec.nat.put n ++ ((Codec.permutation n).list.put ps ++ ((Codec.permutation n).put p ++ xs))

def compilerBits := prefixBits xs ++ groupBits ps p

theorem assemble (hl : xs.length = n) (w : Bits) (s : State)
    (h : s.reg 0 = localBits ps p xs ++ w) (hd : ready s) :
    RunsTo convert s ((s.set 0 w).set 1 (compilerBits ps p xs ++ s.reg 1))
      (1520*(n+1)^4*(ps.length+1)) := by
  simp only [localBits,List.append_assoc] at h
  have hg := convertGroup_run ps p (xs ++ w) s h hd.empty (hd 17 (by decide) le_rfl)
  have he := hg.seq (prefix_run xs w _ (by simp) hd.empty (by simp [hl]))
  simp only [State.set_here,
    State.swap_set _ (show 17 ≠ 0 by decide),State.swap_set _ (show 1 ≠ 0 by decide),
    State.swap_set _ (show 1 ≠ 17 by decide),State.set_set,hl] at he
  rw [State.set_eq _ (show (s.set 0 w).reg 17 = [] from hd 17 (by decide) le_rfl)] at he
  rw [compilerBits,List.append_assoc]
  refine he.mono ?_
  ring_nf
  omega

end GI.RAM.WindowInput
