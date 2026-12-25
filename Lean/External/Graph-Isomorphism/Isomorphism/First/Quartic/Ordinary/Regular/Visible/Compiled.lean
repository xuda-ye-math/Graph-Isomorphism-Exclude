module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Price
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Packets

@[expose] public section

/-!
# Certified exit programs at arbitrary exact frames

The gate inspects the kernel endpoint and the decoder uses the actual
short answer. The proofs are uniform over the degree, both word sizes,
all caller-owned memory and the complete saved word.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

namespace Exit

open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch)
open GI.Quartic.Large.Linear.Engine (Traversal Sample)
open GI.Quartic.Large.Linear.Engine.Gate (Input Receipt)
open GI.Quartic.Large.Replay (record)

variable {d m N p : ℕ} {v : Internal d}

def marked (measure : ℕ) (hd : 5 ≤ d) (G : Frame v) :=
  if G.Reached hd then true :: ShortRead.Second.question measure (G.question hd).pureTop
  else false :: (visibleUpper measure G).input

structure Checked (m N : ℕ) (r : Engine) (measure : ℕ) (hd : 5 ≤ d) (G : Frame v) : Prop where
  length : (visibleUpper measure G).input.length ≤ r.bound N
  test : ∀ w, Batch r.probe (held (k := m) (d := d) (visibleUpper measure G).input w)
    (held (marked measure hd G) w) (r.bound N)
  size : ∀ z, (G.question hd).pureTop.Good z →
    ((G.question hd).pureTop.wireReply z).length ≤ r.bound N
  finish : ∀ e z, (G.question hd).pureTop.Good z → ∀ w,
    Batch r.process
      (held (k := m) (d := d)
        (record ((G.question hd).pureTop.wireReply z) (visibleUpper measure G).input) w)
      (held (v.encodeReply (G.process hd e z).1) w) (r.bound N)

set_option exponentiation.threshold 40000 in
theorem checked (W : Traversal) (m p : ℕ) (measure : ℕ) (hd : 5 ≤ d) (G : Frame v)
    (h : 2 ≤ N^p) (hd' : d ≤ N^p) (hf : (Scales.mk d).W ≤ N^p)
    (hm : measure ≤ N^p) (hv : v.measure ≤ N^p) :
    Checked m N (engine W m p) measure hd G := by
  let x : Sample := ⟨d,hd,v⟩
  let i : GI.Quartic.Large.Linear.Engine.Gate.Input := ⟨x,G,measure⟩
  have hx : i.word.length ≤ (N^p)^9 :=
    Large.Linear.Engine.Exit.visible_size x G h hm hv
  have reply := Large.Linear.Engine.Exit.reply_size x G h hv
  refine ⟨word_bound W m p h (hx.trans (Nat.pow_le_pow_right
      (show 0 < N^p by omega) (by decide))),
    probe_run W m p i h hd' hf hx,fun z hz => word_bound W m p h (reply z hz),?_⟩
  intro e z hz w
  let a : Receipt := ⟨i,z,hz⟩
  exact decode_run W m p a h hd' hf hx (reply z hz) w

end Exit
end GI.Quartic.OrdinaryRAM.Regular

