module

public import GIMachine.First.Compress.Bare
public import GIMachine.First.Request.Restore

@[expose] public section

/-!
# The standalone list compressor on register zero

Only a degree and the counted list are read. The result consists of
the counted compressed generators, without a degree prefix. Register
banks between 30 and the caller's private cutoff remain untouched.
-/

noncomputable section

namespace GI.RAM.First.Compress.Plain

open Window WindowInput

def prepare := Program.seq (readUnary 0 17) (.seq encodeList (.seq insertDegree (clear 17)))
def decode := Program.seq readGens Request.move
def program (k : ℕ) := Program.seq prepare (.seq (block k) decode)
def A (k : ℕ) := factor k + 3000

def prep (n m : ℕ) := 1+(4*n+3)+(1+(880*(n+1)^4*m+32)+(1+60*(n+1)^2+(2*n+1)))

theorem price (n m c : ℕ) :
    1+prep n m + (1 + c*(16+n+m)^E + 1300*(n+2)^5) ≤ (c+3000)*(16+n+m)^E := by
  have hp : prep n m + 1300*(n+2)^5 + 2 ≤ 3000*(16+n+m)^5 := by
    unfold prep
    ring_nf
    omega
  have h := hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (show 5 ≤ E by decide)))
  rw [Nat.add_mul]
  omega

variable {n : ℕ} (ps : List (Window.Table n))

theorem prepare_run (s : State) (hl : low s) :
    RunsTo prepare (s.set 0 (Codec.nat.put n ++ (Codec.permutation n).list.put ps))
      (s.set 1 (numeral n ++ tagged 10 both ps)) (prep n ps.length) := by
  let w := (Codec.permutation n).list.put ps
  have head := readUnary_exec (s.set 0 (Codec.nat.put n ++ w)) (show 0 ≠ 17 by decide)
    n w (State.set_here ..)
  rw [State.set_set,State.set_other _ (show 17 ≠ 0 by decide),hl 17 (by decide),List.append_nil] at head
  have hd : emptyList s := by
    unfold emptyList emptyTable emptyDigits emptySearch
    repeat' first | exact hl _ (by decide) | constructor
  have batch := encodeList_run ps [] ((s.set 0 w).set 17 (ones n)) (by simp [w]) hd
  simp (disch := decide) only [set_order,State.set_other,State.set_set,hl 1 (by decide),
    State.set_eq _ (hl 0 (by decide)),List.append_nil] at batch
  rw [State.swap_set _ (show 17 ≠ 1 by decide)] at batch
  let u := (s.set 1 (tagged 10 both ps)).set 17 (ones n)
  have insert := insertDegree_run n u rfl hd.1.2.1
  simp (disch := decide) only [u,set_order,State.set_other,State.set_here,State.set_set] at insert
  let v := s.set 1 (numeral n ++ tagged 10 both ps)
  have clean := clear_exec (v.set 17 (ones n)) 17 (ones n) (State.set_here ..)
  rw [State.set_set,State.set_eq _ (show v.reg 17 = [] from hl 17 (by decide)),ones_length] at clean
  exact head.within.seq (batch.seq (insert.seq clean.within))

theorem decode_run (s : State) (hl : low s) :
    RunsTo decode (s.set 0 (tagged 10 both (compressGenerators ps)))
      (s.set 0 ((Codec.permutation n).list.put (compressGenerators ps))) (1300*(n+2)^5) := by
  have hd : Window.ready s := by
    unfold Window.ready clean clearRow clearDigits
    repeat' first | exact hl _ (by decide) | constructor
  have hr := readGens_run (compressGenerators ps) []
    (s.set 0 (tagged 10 both (compressGenerators ps))) (by simp) hd
  rw [State.set_set,State.set_eq _ (hl 0 (by decide)),State.set_other _ (show 1 ≠ 0 by decide),
    hl 1 (by decide),List.append_nil] at hr
  have mv := Request.move_run s ((Codec.permutation n).list.put (compressGenerators ps))
    (hl 0 (by decide)) (hl 1 (by decide)) (hl 29 (by decide))
  refine (hr.seq mv).mono ?_
  have bound := GI.Faithful.Payload.list_length (compressGenerators ps)
    (by rw [pow_two]; exact Compact.short_count ps)
  have hp := Nat.mul_le_mul_left (300*(n+1)^3) (Compact.short_count ps)
  unfold GI.Faithful.Payload.listBound GI.Faithful.Payload.permBound at bound
  ring_nf at bound hp ⊢
  omega

theorem run (k : ℕ) {n : ℕ} (ps : List (Window.Table n)) (s : State) (hl : low s) (hh : high k s) :
    RunsTo (program k) (s.set 0 (Codec.nat.put n ++ (Codec.permutation n).list.put ps))
      (s.set 0 ((Codec.permutation n).list.put (compressGenerators ps)))
      (A k * (16+n+ps.length)^E) :=
  ((prepare_run ps s hl).seq ((block_run ps k s hl hh).seq
    (decode_run ps s hl))).mono (price _ _ _)

end GI.RAM.First.Compress.Plain
