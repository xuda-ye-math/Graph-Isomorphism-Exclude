module

public import GIMachine.First.Seed.Block
public import GIMachine.First.Request.Restore
public import GIMachine.Window.Compact.Packet

@[expose] public section

/-!
# Reading only the header and discarding the cell matrix

The packet suffix may be any word. Its entire length is charged to
the cleanup pass. No scan of its internal coset fields is needed.
-/

namespace GI.RAM.First.Seed

open Window WindowInput

variable {p x : ℕ} (ps : List (Window.Table p × Window.Table x))

def release := Program.seq (clear 0) (.seq (clear 25) (clear 26))
def prepare := Program.seq Request.extract release

theorem release_run (s : State) (hl : low s) (w : Bits) :
    RunsTo release (Request.fixed ps (s.set 0 w)) (s.set 27 (Request.args ps))
      (2*w.length+2*x+2*p+5) := by
  let u := Request.fixed ps (s.set 0 w)
  have zero := clear_exec u 0 w (by simp [u,Request.fixed])
  have all := zero.seq ((clear_exec (u.set 0 []) 25 (ones x)
    (by simp [u,Request.fixed])).seq
    (clear_exec ((u.set 0 []).set 25 []) 26 (ones p) (by simp [u,Request.fixed])))
  simp (disch := decide) only [u,Request.fixed,set_order,State.set_set,ones_length,
    State.set_eq _ (hl 0 (by decide)),State.set_eq _ (hl 25 (by decide)),
    State.set_eq _ (hl 26 (by decide))] at all
  exact all.within.mono (by omega)

theorem length (w : Bits) :
    p+x+ps.length+w.length ≤ (Request.header ps ++ w).length := by
  simp only [Request.header,List.length_append,Codec.nat_length]
  omega

theorem preparation_price (p x m l n : ℕ) (h : p+x+m+l ≤ n) :
    1+1800*(p+x+1)^4*(m+1)+(2*l+2*x+2*p+5) ≤ 1900*(n+2)^5 := by
  have he : 1800*(p+x+1)^4*(m+1) ≤ 1800*(n+2)^4*(n+2) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)
  have hb : 1800*(n+2)^4*(n+2) = 1800*(n+2)^5 := by rw [Nat.mul_assoc,← pow_succ]
  rw [hb] at he
  have := Nat.le_self_pow (by decide : 5 ≠ 0) (n+2)
  omega

theorem prepare_run (w : Bits) (s : State) (hl : low s) :
    RunsTo prepare (s.set 0 (Request.header ps ++ w)) (s.set 27 (Request.args ps))
      (1900*((Request.header ps ++ w).length+2)^5) := by
  have hd : emptyList s := by
    unfold emptyList emptyTable emptyDigits emptySearch
    repeat' first | exact hl _ (by decide) | constructor
  have hr := Request.extract_run ps w (s.set 0 (Request.header ps ++ w)) (State.set_here ..)
    hd (hl 25 (by decide)) (hl 26 (by decide)) (hl 27 (by decide))
  rw [State.set_set] at hr
  exact (hr.seq (release_run ps s hl w)).mono (preparation_price _ _ _ _ _ (length ps w))

theorem packet_split (cells : Tables.Matrix p x) :
    (Tables.Packet.mk p x (ps,cells)).encode =
      Request.header ps ++ (Tables.Packet.matrixCodec p x).put cells := by
  rw [Request.header,List.append_assoc,List.append_assoc]
  rfl

end GI.RAM.First.Seed
