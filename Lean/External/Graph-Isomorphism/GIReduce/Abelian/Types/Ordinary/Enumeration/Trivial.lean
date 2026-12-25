module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Trivial
public import GIReduce.Bound.Enumeration.Ordinary.Chart.Packed

@[expose] public section

/-!
# An ordinary visit with zero row mass

Erasing the slots does not change the top domain. The resulting
ordinary node has zero volume even when its padding slot is large.
The ordinary return then proceeds by the existing terminal test.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart.Valid

open GI.Service GI.Faithful GI.Height GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)
    (z : Test H) (action : C.view.ρ.toPerm = H.subtype)
    (degree : t ≤ n) (small : ∀ i, Subsingleton (K i))
    [∀ i, Finite (K i)] {w : ℕ} {v : I → ℕ}
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)

universe i

variable {k : ℕ} {j : Internal d} {R : Ordinary.Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    (go : Mixed.Respond R T k X node)
    (price : Mixed.Budget T k) (hd : 5 ≤ d)
    (reach : Mixed.Reached R k (state K v Q w n t))
    (hl : (Mixed.family R k X).label node = (state K v Q w n t).label)
    {gate : Prop}
    (full : gate → listGroup C.invisible ≤ listGroup z.right.generators)

def enumerationTrivialPacked : Cut.EnumerationPacked C q z gate True go (GI.CFSG.Scale.ledger * total v) :=
  let bound := h.trivialAccount B hb hg z action degree small (v := v) (w := w)
    (A := Mixed.factor d k)
  Cut.EnumerationPacked.wrap hd ((h.erased small).plain_cut.dispatch B hb hg z C.erasedLayout
    (h.erasedGeometry small action degree) go models est price hd reach hl
    (bound.1.le.trans (Nat.zero_le _)) bound.2 (fun _ => full))

end GI.Abelian.Preliminary.Cover.Chart.Valid
