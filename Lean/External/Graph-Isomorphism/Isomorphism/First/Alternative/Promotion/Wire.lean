module

public import Isomorphism.First.Alternative.Promotion.Program

@[expose] public section

/-!
# A single-word interface for the structural caller

The word contains two length-delimited fields and a payload. The
first field is the partition key and stays unchanged. The second
changes from a kernel generator list to the complete register vector.
-/

noncomputable section
namespace GI.RAM.FrameTable.Promotion

open GI.Faithful Driver

def wrap (a b c : Bits) := frame a ++ (frame b ++ c)

theorem wrap_length (a b c : Bits) :
    (wrap a b c).length = 2*a.length + 2*b.length + c.length + 2 := by
  simp only [wrap,List.length_append,frame_length]
  omega

def unpack := Program.seq (restore 20 0 4) (restore 21 0 4)

theorem unpack_run (s : State) (h₄ : s.reg 4 = []) (h₂₀ : s.reg 20 = [])
    (h₂₁ : s.reg 21 = []) (a b c : Bits) :
    RunsTo unpack (s.set 0 (wrap a b c)) (((s.set 20 a).set 21 b).set 0 c)
      (16*a.length + 16*b.length + 15) := by
  have ha := restore_exec (s.set 0 (wrap a b c)) (show 20 ≠ 0 by decide)
    (show 20 ≠ 4 by decide) (by decide) a (frame b ++ c) h₂₀ h₄ rfl
  rw [State.swap_set _ (show 20 ≠ 0 by decide),State.set_set,
    State.swap_set _ (show 0 ≠ 20 by decide)] at ha
  have hb := restore_exec ((s.set 20 a).set 0 (frame b ++ c)) (show 21 ≠ 0 by decide)
    (show 21 ≠ 4 by decide) (by decide) b c h₂₁ h₄ rfl
  rw [State.swap_set _ (show 21 ≠ 0 by decide),State.set_set,
    State.swap_set _ (show 0 ≠ 21 by decide)] at hb
  exact (ha.seq hb).within.mono (by omega)

def enclose (i : ℕ) := Program.seq (save i 0 4) (.op (.pop 0))

theorem enclose_run (s : State) {i : ℕ} (hi : i ≠ 0) (hj : i ≠ 4)
    (h : s.reg i = []) (h₄ : s.reg 4 = []) (v : Bits) :
    RunsTo (enclose i) (s.set i v) (s.set 0 (frame v ++ s.reg 0)) (17*v.length+11) := by
  have hr := save_exec (s.set i v) hi hj (by decide) v (State.set_here ..) (by simp [hj.symm,h₄])
  rw [State.set_set,State.set_eq _ h,State.set_other _ hi.symm] at hr
  have he := hr.seq (Executes.op _ (.pop 0))
  rw [Op.apply,Op.cost,State.set_here,State.set_set,List.tail_cons] at he
  exact he.within.mono (by omega)

def repack := Program.seq (enclose 1) (enclose 20)

theorem repack_run (s : State) (h₁ : s.reg 1 = []) (h₄ : s.reg 4 = [])
    (h₂₀ : s.reg 20 = []) (a b c : Bits) :
    RunsTo repack (((s.set 20 a).set 0 c).set 1 b) (s.set 0 (wrap a b c))
      (17*b.length + 17*a.length + 23) := by
  have hb := enclose_run ((s.set 20 a).set 0 c) (show 1 ≠ 0 by decide) (by decide)
    h₁ h₄ b
  rw [State.set_here,State.set_set,State.swap_set _ (show 20 ≠ 0 by decide)] at hb
  have ha := enclose_run (s.set 0 (frame b ++ c)) (show 20 ≠ 0 by decide) (by decide)
    h₂₀ h₄ a
  rw [State.set_here,State.set_set,State.swap_set _ (show 0 ≠ 20 by decide)] at ha
  rw [State.swap_set _ (show 20 ≠ 0 by decide)]
  apply (hb.seq ha).mono
  omega

variable {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p)

def input := wrap (key t.cell) (list (kernel t)) x.payload.encode
def output := wrap (key t.cell) (installedVector t.frame) t.promote.payload.encode

theorem key_length : (key t.cell).length ≤ width x.degree := by
  have ho := (owners_length t.cell).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ t.length) _)
  rw [key,List.length_append,Codec.nat_length,width]
  have hm := t.length
  ring_nf at ho ⊢
  omega

theorem table_length : (installedVector t.frame).length ≤ 5*allowance x.degree := by
  let s := (State.initial []).set 20 (key t.cell)
  have hs : Free s := by
    intro i hi
    simp [s,State.initial,show i ≠ 20 by omega]
  exact (table_price t.cell (roots (j := t.promote.toInternal) t.frame)
    (lookupList (j := t.promote.toInternal) t.frame) t.length (root_count t)
    (FrameTable.represents (j := t.promote.toInternal) t.frame (terminal_pointwise t)) s hs rfl).2

theorem input_size : (input t).length ≤ 7*width x.degree := by
  rw [input,wrap_length]
  have hk := key_length t
  have hg := short_size _ (kernel_count t)
  have hx : x.payload.encode.length ≤ width x.degree :=
    (Nat.le_add_left _ 16).trans (x.compressed_size x.compact)
  have hn := width_ge (n := x.degree)
  omega

theorem output_size : (output t).length ≤ 15*allowance x.degree := by
  rw [output,wrap_length]
  have hk := key_length t
  have hg := table_length t
  have hx := payload_length t
  have hn := width_ge (n := x.degree)
  have hw := width_le (n := x.degree)
  omega

end GI.RAM.FrameTable.Promotion
