module

public import Isomorphism.First.Alternative.Promotion.Wire

@[expose] public section

/-!
# A uniform one-word program

The local result can be used in a continuation with an arbitrary
private register bank. The external result also counts all input
and output bits.
-/

noncomputable section
namespace GI.RAM.FrameTable.Promotion

open GI.Faithful

def word (k : ℕ) := Program.seq unpack (.seq (program k) repack)
def external := Program.seq (word 0) (move 0 1)

variable {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p) (k : ℕ)

theorem word_run (s : State) (hs : Ports k s) :
    RunsTo (word k) (s.set 0 (input t)) (s.set 0 (output t))
      ((factor k+180)*work x.degree) := by
  have hu := unpack_run s (hs.1 4 (by decide)) (hs.1 20 (by decide)) (hs.1 21 (by decide))
    (key t.cell) (list (kernel t)) x.payload.encode
  have hp := run t k _ (layout t k hs)
  have hr := repack_run s (hs.1 1 (by decide)) (hs.1 4 (by decide)) (hs.1 20 (by decide))
    (key t.cell) (installedVector t.frame) t.promote.payload.encode
  apply (hu.seq (hp.seq hr)).mono
  have hk := key_length t
  have hv := table_length t
  have hg := short_size _ (kernel_count t)
  have hw := width_le (n := x.degree)
  have he := allowance_le x.degree
  have hn := work_ge x.degree
  rw [Nat.add_mul]
  omega

theorem external_run :
    RunsIn external (input t) (output t) ((factor 0+360)*(x.degree+2)^exponent) := by
  let s := State.initial []
  have hs : Ports 0 s := by
    constructor <;> intro i _ <;> simp [s,State.initial]
  have hm := move_empty s (show 0 ≠ 1 by decide) (by decide) (by decide)
    (output t) (hs.1 0 (by decide)) (hs.1 1 (by decide)) (hs.1 19 (by decide))
  have he := (word_run t 0 s hs).seq hm
  have hi : s.set 0 (input t) = State.initial (input t) := by
    simp [s,State.set,State.initial]
  rw [hi] at he
  apply he.application (State.set_here ..)
  have hu := input_size t
  have hv := output_size t
  have hw := width_le (n := x.degree)
  have ha := allowance_le x.degree
  have hn := work_ge x.degree
  change _ ≤ (factor 0+360)*work x.degree
  rw [Nat.add_mul,Nat.add_mul (factor 0)]
  omega

end GI.RAM.FrameTable.Promotion
