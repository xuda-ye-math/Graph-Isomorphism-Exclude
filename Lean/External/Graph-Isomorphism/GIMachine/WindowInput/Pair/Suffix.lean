module

public import GIMachine.WindowInput.Pair.Mark
public import GIMachine.WindowInput.Pair.Sides

@[expose] public section

/-!
# Placing the shift before the diagonal

The two separate inverse permutations act on the coordinates of the
square. Both temporary tables are erased before returning to the caller.
-/

namespace GI.RAM.WindowInput.Pair

open Window

variable {n : ℕ}

def suffixBits (p q : Table n) :=
  (Codec.permutation (n*n)).put (pairedTable p⁻¹ q⁻¹) ++ gridBits (@marked n)

def suffix := Program.seq marker (emit (some 19) (some 20))

theorem suffix_run (p q : Table n) (s : State)
    (hp : s.reg 19 = (Codec.permutation n).put p⁻¹)
    (hq : s.reg 20 = (Codec.permutation n).put q⁻¹)
    (hd : s.reg 25 = ones n) (he : emptyTable s) :
    RunsTo suffix s (s.set 1 (suffixBits p q ++ s.reg 1)) (285*(n+1)^4) := by
  have hm := marker_run n s hd he.2.1 he.1 he.2.2.2.1.1
  have ha : Stored s p⁻¹ (some 19) := ⟨by decide,hp⟩
  have hb : Stored s q⁻¹ (some 20) := ⟨by decide,hq⟩
  have hr := hm.seq (emit_run (ha.set (show 1 ≤ 8 by decide) _)
    (hb.set (show 1 ≤ 8 by decide) _) (by simp [hd]) he.2.1 (by simp [he.1])
    (by simp [he.2.2.2.1.1]))
  rw [State.set_here,State.set_set] at hr
  rw [suffixBits,List.append_assoc]
  refine hr.mono ?_
  ring_nf
  omega

def writeSuffix := Program.seq suffix (.seq (clear 19) (clear 20))

theorem writeSuffix_run (p q : Table n) (s : State) (hd : s.reg 25 = ones n) (he : emptyTable s)
    (h₁₉ : s.reg 19 = []) (h₂₀ : s.reg 20 = []) :
    RunsTo writeSuffix
      ((s.set 19 ((Codec.permutation n).put p⁻¹)).set 20 ((Codec.permutation n).put q⁻¹))
      (s.set 1 (suffixBits p q ++ s.reg 1)) (300*(n+1)^4) := by
  let t := (s.set 19 ((Codec.permutation n).put p⁻¹)).set 20 ((Codec.permutation n).put q⁻¹)
  have hr := (suffix_run p q t (by simp [t]) (by simp [t]) hd he).seq
    ((clear_exec _ 19 ((Codec.permutation n).put p⁻¹) (by simp [t])).seq
      (clear_exec _ 20 ((Codec.permutation n).put q⁻¹) (by simp [t]))).within
  simp (disch := decide) only [t,State.set_other,State.swap_set _ (show 1 ≠ 19 by decide),
    State.swap_set _ (show 1 ≠ 20 by decide),State.swap_set _ (show 20 ≠ 19 by decide),
    State.set_set,State.set_eq _ h₁₉,State.set_eq _ h₂₀] at hr
  refine hr.mono ?_
  have hp := table_length p⁻¹
  have hq := table_length q⁻¹
  ring_nf at hp hq ⊢
  omega

end GI.RAM.WindowInput.Pair
