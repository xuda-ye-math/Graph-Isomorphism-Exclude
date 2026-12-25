module

public import Isomorphism.First.Alternative.Ordinary.Layout
public import Isomorphism.First.Alternative.Ordinary.Packet

@[expose] public section

/-!
# Separate synchronous interfaces for cut and whole frames

Both blocks start with two framed fields followed by an internal
payload. The second runs on a single compact presentation, with
an arbitrary saved word from the first. Neither block has to build
the registered frame of the other.
-/

noncomputable section
namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.RAM GI.Faithful Candidate Candidate.Source

variable {k d : ℕ} {B : Family}

theorem whole_entry (n : ℕ) (j : Internal d) (hc : j.Compact) (w : Bits) :
    Batch FrameTable.Single.prepare (held (k := k) (d := d) n j.payload.encode w)
      (held n (FrameTable.Single.word j) w) (4450*(j.degree+2)^15) := by
  intro a
  have h := (held_ports a n w).1
  have e := FrameTable.Single.prepare_run j ((held n [] w a).set 0 j.payload.encode)
    (by
      intro i hi hj
      rw [State.set_other _ (show i ≠ 0 by omega)]
      exact h i (by omega)) (h 15 (by decide)) (State.set_here ..)
  rw [State.set_set,held_write,held_write] at e
  have hm := Nat.pow_le_pow_left (j.compressed_size hc) 3
  rw [← Nat.pow_mul] at hm
  exact e.mono (Nat.mul_le_mul_left 4450 hm)

structure FirstBlock (k : ℕ) (B : Family) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree),
    (Scales.mk d).P < x.degree+2 → ∀ f : B.Responses x,
    (∀ j : B.strategy.params.First x, j.val.Good (f j)) →
    let t := B.pick.choose hd x hs
    let q := B.firstBody hd t hs.le
    ∃ n, Eval (firstChannel k B x f) code (live x.degree (FrameTable.Promotion.output t))
      (live x.degree (t.promote.encodeReply (q.run f))) (q.requests f) n ∧
      n ≤ A*(x.degree+2+d+q.localCost f)^b

structure SecondBlock (k : ℕ) (B : Family) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d) (j : B.strategy.params.First x),
    j.val.Compact → ∀ g : Replies B.strategy.params x,
    (∀ y : Proposal B.strategy.params x, y.val.Good (g y)) → ∀ w : Bits,
    let q := (B.strategy.services d hd).passes.second x j
    ∃ n, Eval (channel k x g) code (held x.degree (FrameTable.Single.word j.val) w)
      (held x.degree (j.val.encodeReply (q.run g)) w) (q.requests g) n ∧
      n ≤ A*(x.degree+2+d+(j.val.degree+2)+q.localCost g+w.length)^b

namespace SecondBlock

variable (S : SecondBlock k B)

def expand (p : Block) := Block.seq (.basic FrameTable.Single.prepare) p

def factor := 1+4450+S.A
def power := max 15 S.b

theorem expanded (hd : 5 ≤ d) (x : Faithful.Input d) (j : B.strategy.params.First x)
    (hc : j.val.Compact) (g : Replies B.strategy.params x)
    (hg : ∀ y : Proposal B.strategy.params x, y.val.Good (g y)) (w : Bits) :
    let q := (B.strategy.services d hd).passes.second x j
    let C := firstChannel k B x (B.responses hd x g)
    ∃ n, Eval (channel k x g) (expand S.code) (C.before j w) (C.after j w)
      (q.requests g) n ∧
      n ≤ S.factor*(x.degree+2+d+(j.val.degree+2)+q.localCost g+w.length)^S.power := by
  obtain ⟨n,hr,hn⟩ := S.run d hd x j hc g hg w
  have e := Eval.basic (C := channel k x g) (whole_entry x.degree j.val hc w)
    (fun a => held_clean a _ _ _)
  have a := e.seq hr
  rw [List.nil_append] at a
  exact ⟨_,a,sum_bound (by omega) (by omega) le_rfl le_rfl hn⟩

end SecondBlock
end GI.Graph.FirstPlans.Alternative.Promoted
