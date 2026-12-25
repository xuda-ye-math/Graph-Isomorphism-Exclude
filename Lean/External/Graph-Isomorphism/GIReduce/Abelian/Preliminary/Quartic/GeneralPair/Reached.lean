module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Matching
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Top

@[expose] public section

/-!
# Matching at a reached preliminary task

The containing vector job pays for the marks. All other size and
service estimates follow from the mixed path and the common plan.
-/

noncomputable section

namespace GI.Abelian.Preliminary.GeneralPair

open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Quartic Match

universe v z

variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    [Fintype I] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {d s b n : ℕ}
    {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {B : Branch.{v,z,0}} {x : B.Node}
    (C : Cover.Chart H Q I n) (z : Test H) (q : H →* G) (gate : Prop)
    (go : B.Calls (fun y : R.Request t.rules => y.val.Reply) x)
    (hc : C.Valid q π e)
    (m : Moves π e) (hp : Function.Surjective π)
    (uniform : ∀ i j, Nonempty (K i ≃* K j)) (nontrivial : ∀ i, Nontrivial (K i))
    (hg : GammaHat d G) (U : Numbered d s Q)
    [Finite Q] {hd : 5 ≤ d} {k w : ℕ} {r : Rules} (S : Core t hd k)
    (budget : Bounds t b (lateTable t) r) (hlarge : 126 ≤ t.a)
    {v : I → ℕ} (adm : ∀ i, Admissible (K i) (v i))
    (reach : Mixed.Reached R b (state K v Q w n s))
    (hm : total v ≤ 2 * R.maxLog) (selected : C.selected = true)
    (normalized : gate → (side q z.left).map π = (side q z.right).map π ∧
      z.left.rep = 1 ∧ π (q z.right.rep) = 1)

def reached : Branch.Fragment go (Tables.Answer H)
      (fun a => gate → (Cover.question (C.computed.action C) z.left z.right).Correct a)
      True 0 0 (work t j / 6) (calls t j / 6) :=
  matching C z q gate go hc m hp uniform nontrivial hg U S.order hd hlarge (budget.late j)
    budget.paths S.tables S.correct S.priced adm
    (Mixed.Reached.domain_bound reach S.models S.estimates budget.paths) hm
    (Mixed.Reached.top reach S.models S.estimates budget.paths) selected normalized

end GI.Abelian.Preliminary.GeneralPair
