module

public import GIMachine.First.Compress.Block
public import GIMachine.First.Request.Restore

@[expose] public section

/-!
# Writing the compact faithful payload

Each decoded coset is present, so its leading option bit is removed.
The new zero field between the cover generators and the cosets records
the empty denominator list. The final header uses the preserved degree.
-/

noncomputable section

namespace GI.RAM.First.Compress

open Window GI.Faithful

variable {n : ℕ} (gs : List (Window.Table n)) (a b : GeneratorCoset (Window.Table n))

def short (a : GeneratorCoset (Window.Table n)) :=
  (Payload.cosetCodec n).put ⟨compressGenerators a.generators,a.rep⟩

def readCoset := Program.seq readReply (.op (.pop 1))

def lists := Program.seq readCoset (.seq readCoset (.seq (.op (.push 1 false)) readGens))

def decode := Program.seq lists (.seq (prependUnary 17 1) Request.move)

private theorem count (gs : List (Window.Table n)) :
    (compressGenerators gs).length ≤ 2*n*(2*n) :=
  (Compact.short_count gs).trans (Nat.mul_le_mul (by omega) (by omega))

theorem readCoset_run (a : GeneratorCoset (Window.Table n)) (s : State)
    (tail out : Bits) (hd : Window.ready s) :
    RunsTo readCoset ((s.set 0 (reply a ++ tail)).set 1 out)
      ((s.set 0 tail).set 1 (short a ++ out)) (1200*(n+1)^5+2) := by
  let u := (s.set 0 (reply a ++ tail)).set 1 out
  have h := readReply_some a.rep⁻¹ (compressGenerators a.generators) u tail
    (by simp [u,reply]) hd
  have hr := h.seq (Executes.op _ (.pop 1)).within
  simp (disch := decide) only [u,set_order,Op.apply,Op.cost,State.set_set,State.set_here,
    List.tail_cons,packet,inv_inv] at hr
  exact hr.mono (by have := conversion_bound _ (count a.generators); omega)

def body := (Codec.permutation n).list.put (compressGenerators gs) ++
  false :: (short a ++ short b)

theorem lists_run (s : State) (h₀ : s.reg 0 = []) (h₁ : s.reg 1 = []) (hd : Window.ready s) :
    RunsTo lists (s.set 0 (result gs a b)) (s.set 1 (body gs a b)) (3600*(n+1)^5+8) := by
  let w := tagged 10 both (compressGenerators gs)
  have right := readCoset_run b s (reply a ++ w) [] hd
  rw [State.set_eq _ (show (s.set 0 (reply b ++ (reply a ++ w))).reg 1 = [] from h₁),
    List.append_nil] at right
  have left := readCoset_run a s w (short b) hd
  let z := (s.set 0 w).set 1 (false :: (short a ++ short b))
  have mark := Executes.op ((s.set 0 w).set 1 (short a ++ short b)) (.push 1 false)
  simp only [Op.apply,Op.cost,State.set_here,State.set_set] at mark
  have gens := readGens_run (compressGenerators gs) [] z (by rw [List.append_nil]; rfl) hd
  simp (disch := decide) only [z,set_order,State.set_set,State.set_here,State.set_eq _ h₀] at gens
  refine (right.seq (left.seq (mark.within.seq gens))).mono ?_
  have := conversion_bound _ (count gs)
  omega

theorem target_length : (target gs a b).length ≤ (n+2)^5 := by
  apply (Nat.le_add_left _ 16).trans
  apply le_trans _ (Payload.polynomial _)
  simp only [target,Payload.encode,Payload.bodyCodec,Codec.pair,List.length_append,Codec.nat_length]
  refine Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add ?_ (Nat.add_le_add ?_
    (Nat.add_le_add ?_ ?_))) _) _
  · exact Payload.list_length _ (by rw [pow_two]; exact Compact.short_count gs)
  · exact Payload.list_length _ (by simp)
  · exact Payload.coset_length _ (by rw [pow_two]; exact Compact.short_count a.generators)
  · exact Payload.coset_length _ (by rw [pow_two]; exact Compact.short_count b.generators)

theorem decode_run (s : State) (hl : low s) :
    RunsTo decode ((keep s n).set 0 (result gs a b)) (s.set 0 (target gs a b))
      (3700*(n+2)^5) := by
  have hd : Window.ready s := by
    unfold Window.ready clean clearRow clearDigits
    repeat' first | exact hl _ (by decide) | constructor
  have ready := lists_run gs a b (keep s n) (hl 0 (by decide)) (hl 1 (by decide)) hd
  have head := prependUnary_exec ((keep s n).set 1 (body gs a b))
    (show 17 ≠ 1 by decide) n rfl
  rw [State.swap_set _ (show 1 ≠ 17 by decide),State.set_set,State.set_here] at head
  unfold keep at head
  rw [State.set_set,State.set_eq _ (hl 17 (by decide))] at head
  have next := Request.move_run s (target gs a b) (hl 0 (by decide))
    (hl 1 (by decide)) (hl 29 (by decide))
  refine (ready.seq (head.within.seq next)).mono ?_
  have hu := target_length gs a b
  ring_nf at hu ⊢
  omega

end GI.RAM.First.Compress
