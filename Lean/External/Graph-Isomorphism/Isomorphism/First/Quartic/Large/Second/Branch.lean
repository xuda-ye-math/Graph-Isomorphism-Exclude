module

public import Isomorphism.First.Quartic.Large.Second.Child
public import Isomorphism.First.Quartic.Large.Second.Return

@[expose] public section

/-!
# The branch after top projection

The test reads the leading bit in slot zero. A rejection only clears
the temporary packet. On success the block issues exactly one faithful
request, decodes the reply and restores the saved continuation.
-/

noncomputable section

namespace GI.Quartic.Large.Whole

open GI.RAM GI.RAM.Formula
open GI.RAM.ShortRead.Second (keep)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)
open GI.Graph.FirstPlans.Alternative.Promoted (held held_clean)

def branch (k : ℕ) : Block :=
  .branch (.top 0)
    (.seq (.basic (to_child k).choose) (.seq .call (.basic (from_child k).choose)))
    (.basic (clear (32+k)))

variable {p : Faithful.Parameters} {d : ℕ} (hd : 5 ≤ d) (x : Faithful.Input d)
    (j : First p x) (r : Request p j.val)

def following (a : r.val.topQuestion.Reply) :
    Query (fun y : Proposal p x => y.val.Reply) r.val.Reply :=
  Query.reindex (relabel hd x j) (diagonal hd j.val r a)

theorem rejected (g : Replies p x) :
    (following hd x j r none).requests g = [] ∧ (following hd x j r none).run g = none :=
  ⟨rfl,rfl⟩

theorem forwarded (g : Replies p x) (z : GeneratorCoset r.val.Top) :
    let y := relabel hd x j (child hd j.val r z)
    (following hd x j r (some z)).requests g = [y] ∧
      (following hd x j r (some z)).run g = r.val.restore r.val.computed z (g y) :=
  ⟨rfl,rfl⟩

theorem branch_run (k : ℕ) :
    ∃ b : ℕ → ℕ, Poly b ∧ ∀ {p : Faithful.Parameters} {d : ℕ} (hd : 5 ≤ d)
      (x : Faithful.Input d) (j : First p x) (r : Request p j.val)
      (a : r.val.topQuestion.Reply) (g : Replies p x) (w : Bits) (N : ℕ),
      r.val.topQuestion.Good a → (∀ y : Proposal p x, y.val.Good (g y)) →
      r.val.measure ≤ N → w.length ≤ N →
      let q := following hd x j r a
      ∃ m, Eval (channel k x g) (branch k)
        (extra x.degree (r.val.topReply a) w r.val.encode)
        (held x.degree (r.val.wireReply (q.run g)) w) (q.requests g) m ∧ m ≤ b N := by
  obtain ⟨f,hf,send⟩ := (to_child k).choose_spec
  obtain ⟨g,hg,back⟩ := (from_child k).choose_spec
  have hb := ((((Poly.const 5).add hf).add hg).add ((Poly.const 2).mul Poly.input))
  refine ⟨_,hb,?_⟩
  intro p d hd x j r a s w N ha hs hr hw q
  have he : r.val.encode.length ≤ N := (Nat.le_add_left _ _).trans hr
  unfold q
  cases a with
  | none =>
    rw [(rejected hd x j r s).1,(rejected hd x j r s).2]
    have clean := clear_copy k d x.degree (r.val.topReply none) w r.val.encode
    have stop := Eval.basic (C := channel k x s) clean (fun a => held_clean a _ _ _)
    refine ⟨1+(2*r.val.encode.length+1),.branch (f := false) ?_ stop,by omega⟩
    intro u
    rw [Test.eval,extra_zero]
    rfl
  | some z =>
    rw [(forwarded hd x j r s z).1,(forwarded hd x j r s z).2]
    let y := relabel hd x j (child hd j.val r z)
    have prep := Eval.basic (C := channel k x s) (send x.degree r.val z w N ha hr hw)
      (fun a => held_clean a _ _ _)
    have ask := Eval.call (C := channel k x s) y (keep r.val z w)
    have done := Eval.basic (C := channel k x s)
      (back x.degree r.val z w N (s y) ha hr hw (hs y)) (fun a => held_clean a _ _ _)
    have run := prep.seq (ask.seq done)
    refine ⟨1+(1+f N+(1+1+g N)),.branch (f := true) ?_ run,by omega⟩
    intro u
    rw [Test.eval,extra_zero]
    rfl

end GI.Quartic.Large.Whole
