module

public import GIReduce.Bound.LogSquared.Synchronized.Single
public import Isomorphism.LogSquared.GuardRAM.Plain

@[expose] public section

/-! # Visible ordinary children of a synchronized single test -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Synchronized
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Match
open GI.Abelian.Preliminary.Match.Motion GI.FiniteAlgebra.Transport Track Focused
universe v z
open GI.Service
variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Cover.Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)
    (z : Test H) (L : C.Layout) (data : h.plain_cut.Geometry L)
    (main : GI.CFSG)

universe i

variable {k m : ℕ} {j : Internal d} {R : Ordinary.Frame j} {c : Rules} {l u : ℕ}
    {X : Tariff.Auxiliary.{i}} {node : Track.Ticket R k ⊕ X.Job}
    (go : Track.Respond R k X c l u node)
    (r : Track.Reserve R k c u) (hd : 5 ≤ d) {state : Mixed.State}
    (reach : Track.Reaches R k state)
    (hl : (Track.family R k X).label node = state.label)
    (hk : ((Track.family R k X).label node).kind = .preliminary)
    {gate : Prop} {work calls : ℕ} (a fee : ℕ)
    (budget : returnCost j k a + fee + fee ≤ work) (one : 1 ≤ calls)
    (full : gate → listGroup C.invisible ≤ listGroup z.right.generators)
    (hm : (Track.family R k X).mass node = m)
    (finish : Tables.Answer H → (Track.family R k X).Reply node)
    (sound : gate → ∀ b, z.Correct b → (Track.family R k X).Good node (finish b))

theorem only_single
    (small : (h.plain_cut.frame B hb hg z L data).taskMass ≤ GI.CFSG.Scale.ledger * m)
    (edge : Mixed.Edge d (Track.weight d k) state
      (Mixed.ordinary (h.plain_cut.frame B hb hg z L data)))
    (f : Inputs R c l u)
    (ok : L.Masked ∨ (h.plain_cut.frame B hb hg z L data).taskMass = 0) :
    Stages.Only X node ((single h B hb hg z L data main go r hd reach hl hk
      a fee budget one full hm finish sound small edge).visits f) := by
  let D := h.plain_cut
  exact Stages.Return.descent X main (D.job_compact B hb hg z) r go reach hl
    (D.frame_exact B hb hg z L data) edge hd a f
    (ok.imp_left (D.frame_pointwise B hb hg z L data))

end GI.LogSquared.Wide.Synchronized
end
