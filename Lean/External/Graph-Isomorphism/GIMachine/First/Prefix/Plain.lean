module

public import GIMachine.First.Prefix.Block
public import GIMachine.First.Prefix.Prepare

@[expose] public section

/-!
# The standalone prefix stabilizer on register zero

The public input gives the prefix length, degree and counted
generator list in that order. The output is a counted list alone.
The command restores all other registers and memory, including the
private register bank below the caller's compiler cutoff.
-/

noncomputable section

namespace GI.RAM.First.Prefix

open Window

def program (k : ℕ) := Program.seq (prepare k) (.seq (block k) Compress.Plain.decode)

def A (k : ℕ) := factor k + 3000

theorem decode_run {N : ℕ} (ps : List (Window.Table N)) (hp : ps.length ≤ N*N)
    (s : State) (hl : low s) :
    RunsTo Compress.Plain.decode (s.set 0 (tagged 10 both ps))
      (s.set 0 ((Codec.permutation N).list.put ps)) (1300*(N+2)^5) := by
  have hd : Window.ready s := by
    unfold Window.ready clean clearRow clearDigits
    repeat' first | exact hl _ (by decide) | constructor
  have hr := readGens_run ps [] (s.set 0 (tagged 10 both ps)) (by simp) hd
  rw [State.set_set,State.set_eq _ (hl 0 (by decide)),State.set_other _ (show 1 ≠ 0 by decide),
    hl 1 (by decide),List.append_nil] at hr
  have mv := Request.move_run s ((Codec.permutation N).list.put ps)
    (hl 0 (by decide)) (hl 1 (by decide)) (hl 29 (by decide))
  refine (hr.seq mv).mono ?_
  have bound := GI.Faithful.Payload.list_length ps (by rw [pow_two]; exact hp)
  have work := Nat.mul_le_mul_left (300*(N+1)^3) hp
  unfold GI.Faithful.Payload.listBound GI.Faithful.Payload.permBound at bound
  ring_nf at bound work ⊢
  omega

theorem total {m n : ℕ} (hm : m ≤ n) (r c : ℕ) :
    1+prep m n r + (1 + c*(16+n+r)^E + 1300*(n+2)^5) ≤ (c+3000)*(16+n+r)^E := by
  have hm' : prep m n r ≤ prep n n r := by unfold prep; gcongr
  have hp : prep n n r + 1300*(n+2)^5 + 2 ≤ 3000*(16+n+r)^5 := by
    unfold prep Compress.Plain.prep
    ring_nf
    omega
  have h := hp.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (show 5 ≤ E by decide)))
  rw [Nat.add_mul]
  omega

theorem run (k : ℕ) {N : ℕ} (m : ℕ) (hm : m ≤ N) (gs : List (Window.Table N))
    (s : State) (hl : low s) (hh : high k s) :
    RunsTo (program k)
      (s.set 0 (Codec.nat.put m ++ (Codec.nat.put N ++ (Codec.permutation N).list.put gs)))
      (s.set 0 ((Codec.permutation N).list.put (FrameTable.Kernel.prefix m gs)))
      (A k * (16+N+gs.length)^E) :=
  ((prepare_run k m gs s hl hh).seq ((block_run m gs hm k s hl hh).seq
    (decode_run _ (FrameTable.Kernel.prefix_length m gs) s hl))).mono (total hm _ _)

end GI.RAM.First.Prefix
