module

public import GITheory.FPT.Ledger
public import GIReduce.Abelian.Preliminary.Controller.Action
public import GIReduce.Abelian.Preliminary.RebaseKernel

@[expose] public section

/-!
# Common interface of the preliminary scripts

The protocol records exactly which local and recursive tests were
visited. Local implementation fees are charged by the fragment
handlers. Decoding and normalization preserve the visited sequence.
-/

namespace GI.Abelian.Preliminary

open GI.FiniteAlgebra.Transport

variable {H P U : Type} [Group H] [Group P] [Group U] {G : Type*} [Group G]
    (r : Request H) (q : H →* G) (Z : Subgroup G)
    (p : Query (@Stage.Reply H P U) r.Reply)

structure Spec : Prop where
  schedule : ∀ f, Stage.Schedule (p.requests f)
  localCost : ∀ f, p.localCost f = 0
  correct : ∀ f, (∀ s ∈ p.requests f, Stage.Good q Z s (f s)) → r.Good q (p.run f)

theorem cheap (h : r.Full q) : Spec r q Z (r.conversion (P := P)) :=
  ⟨r.conversion_schedule,fun _ => rfl,fun f => r.conversion_correct q f Z h⟩

variable {Q : Type*} [Group Q] (θ : H →* Q) (L : GI.Faithful.Lifts θ r.left)

def translate : Query (@Stage.Reply H P U) r.Reply :=
  p.bind fun a => .done (r.restore θ L a)

theorem translated (π : G →* Q) (hθ : θ = π.comp q) (hfull : r.left.map θ = ⊤)
    (h : Spec (r.rebase θ L) q Z p) : Spec r q Z (translate r p θ L) := by
  constructor
  · intro f
    rw [translate,Query.requests_bind,Query.requests,List.append_nil]
    exact h.schedule f
  · intro f
    rw [translate,Query.localCost_bind,Query.localCost,add_zero]
    exact h.localCost f
  intro f hf
  rw [translate,Query.requests_bind,Query.requests,List.append_nil] at hf
  rw [translate,Query.run_bind,Query.run]
  exact r.rebase_answer θ L q π hθ hfull _ (h.correct f hf)

noncomputable section

open GI.Tasks GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (fun z : R.Request C => z.val.Reply) x}
    {a b work calls : ℕ} {r q Z p}

def Spec.action (s : Spec r q Z p)
    (t : Controller go p (Stage.Good q Z) a b work calls)
    (hk : (B.label x).kind = .preliminary)
    (ha : (a : ℝ) ≤ GI.CFSG.Scale.ledger * B.mass x) (hb : (b : ℝ) ≤ 2048 * B.mass x)
    (finish : r.Reply → B.Reply x) (sound : ∀ y, r.Good q y → B.Good x (finish y)) :
    Branch.Action go (0 + 3*work) (3*calls) :=
  t.action hk ha hb finish s.schedule (fun f => (s.localCost f).le)
    (fun f h => sound _ (s.correct f h))

end

end GI.Abelian.Preliminary
