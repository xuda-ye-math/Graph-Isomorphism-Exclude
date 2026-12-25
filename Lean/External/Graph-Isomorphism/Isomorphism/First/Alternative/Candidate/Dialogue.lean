module

public import Isomorphism.First.Alternative.Candidate.Prefix
public import Isomorphism.First.Alternative.Window

@[expose] public section

/-!
# Local dialogues before testing recursive candidates

The structural algorithm emits every proposed packet, including those
that will be resolved immediately. It stores the parent degree and a
private continuation word. The same resume block receives a coset and
that word in both cases. The algorithm never needs the child guard.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate

open GI.RAM GI.RAM.Driver GI.Graph.FirstPlans.Alternative.Direct GI.Faithful.Window

variable {d : ℕ}

abbrev Proposal (p : Faithful.Parameters) (x : Faithful.Input d) :=
  (p.presentation d).Proposed x

abbrev Replies (p : Faithful.Parameters) (x : Faithful.Input d) :=
  ∀ y : Proposal p x, y.val.Reply

abbrev Plan (p : Faithful.Parameters) (x : Faithful.Input d) :=
  Query (fun y : Proposal p x => y.val.Reply) x.Reply

abbrev Child (x : Faithful.Input d) := (Faithful.layout d).Child x

abbrev Children (x : Faithful.Input d) := ∀ z : Child x, z.val.Reply

inductive Dialogue (k : ℕ) (B : Code) {p : Faithful.Parameters} (x : Faithful.Input d)
    (g : Replies p x) : Plan p x → Entry → ℕ → Prop where
  | done {e : Entry} {a : x.Reply} {n : ℕ}
      (emit : Emits k d B e (fun s tail => registers.returned s (x.encodeReply a) tail) n) :
      Dialogue k B x g (.done a) e (e.ticks+n)
  | charge {e : Entry} {q n} (w : ℕ) (next : Dialogue k B x g q e n) :
      Dialogue k B x g (.charge w q) e n
  | ask {e : Entry} {y : Proposal p x} {cont : y.val.Reply → Plan p x}
      {rest : Bits} {n m : ℕ}
      (emit : Emits k d B e (fun s tail =>
        pending k s tail y.val.payload.encode (saved x.degree rest)) n)
      (next : Dialogue k B x g (cont (g y))
        (.resume (y.val.encodeReply (g y)) (saved x.degree rest)) m) :
      Dialogue k B x g (.ask y cont) e (e.ticks+n+m)

variable {p : Faithful.Parameters} (b : ℕ) (x : Faithful.Input d)

def handle (y : Proposal p x) : Query (fun z : Child x => z.val.Reply) y.val.Reply :=
  if h : Faithful.route (Scales.mk d).P x.degree y.val.degree = .recurse then
    Query.request (Reply := fun z : Child x => z.val.Reply) ⟨y.val, h⟩
  else
    let r := Faithful.Window.apply Bridge.algorithm b y.val
    .charge r.2 (.done r.1)

theorem induced_good (f : Children x) (hf : ∀ z : Child x, z.val.Good (f z))
    (y : Proposal p x) : y.val.Good (Query.induced (handle b x) f y) := by
  unfold Query.induced handle
  split
  · rename_i h
    exact hf ⟨y.val, h⟩
  · exact Faithful.Window.correct Bridge.algorithm b y.val Bridge.correct

theorem expansion (M : Strategy) (hd : 5 ≤ d) (hs : 1 < x.degree)
    (hp : (Scales.mk d).P < x.degree + 2) :
    (drivers M b d hd).step x =
      ((M.services d hd).passes.stage.expand x hs hp).substitute (handle b x) := by
  unfold drivers Actual.driver Faithful.Stage.driver
  dsimp only
  split
  · rename_i h
    exact False.elim (Nat.not_le_of_gt hs h)
  split
  · rename_i h
    exact False.elim (Nat.not_le_of_gt hp h)
  · rfl

end GI.Graph.FirstPlans.Alternative.Candidate
