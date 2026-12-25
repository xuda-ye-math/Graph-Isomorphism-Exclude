module

public import GIMachine.Window.Divide
public import GIMachine.Perm.Apply

@[expose] public section

/-!
# Projecting a table by diagonal access

Only the leading permutation is inspected. The access operation must
pay for the complete input register, including the untouched suffix.
-/

namespace GI.RAM.Window.Projection

variable {n : ℕ} (p : Table n)

def point := Program.seq packIndex (.seq (access 0 3 5 6) unpackIndex)

def fee (n len : ℕ) := 40*(n+1)^2 + 19*len + 13

theorem point_run (s : State) (i : Fin n) (w : Bits)
    (h : s.reg 0 = (Codec.permutation (n*n)).put (square n p) ++ w)
    (hd : s.reg 7 = ones n) (hi : s.reg 3 = ones (i.val+1))
    (ha : s.reg 4 = []) (he : s.reg 5 = []) (hf : s.reg 6 = []) :
    RunsTo point s (s.set 3 (ones ((p i).val+1))) (fee n (s.reg 0).length) := by
  let t := s.set 3 (ones ((corner i).val+1))
  obtain ⟨c,hc,hb⟩ := access_head (s := t) (show 0 ≠ 5 by decide)
    (show 0 ≠ 6 by decide) (square n p) (corner i) w h (State.set_here ..) he hf
  rw [square_apply] at hc
  have hr := (pack_index s i hd hi ha he).seq
    (hc.within.seq (unpack_index _ (p i) hd (State.set_here ..) ha he hf))
  simp only [t, State.set_set] at hr
  change c ≤ 19 * (s.reg 0).length + 11 at hb
  exact hr.mono (by unfold fee; omega)

theorem point_spec {s : State} (w : Bits)
    (h : s.reg 0 = (Codec.permutation (n*n)).put (square n p) ++ w)
    (hd : s.reg 7 = ones n) (he : s.reg 5 = []) (hf : s.reg 6 = []) :
    ComputesEntry s point p (fee n (s.reg 0).length) := by
  intro t ht ha i hi
  have hz := ht 0 (.inl rfl)
  rw [← hz]
  exact point_run p t i w (hz.trans h) ((ht 7 (.inr (by decide))).trans hd) hi ha
    ((ht 5 (.inr (by decide))).trans he) ((ht 6 (.inr (by decide))).trans hf)

end GI.RAM.Window.Projection
