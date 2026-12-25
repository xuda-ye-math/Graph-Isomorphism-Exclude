module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Cheap
public import GIReduce.Bound.Enumeration.Ordinary.Chart.Packed

@[expose] public section

/-!
# A direct ordinary visit when row costs are already bounded

This construction needs neither an irreducibility promise on the
row groups nor a selection test. The child keeps the original
denominator and therefore the exact original row costs.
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
    (z : Test H) (L : C.Layout) (data : h.plain_cut.Geometry L)
    [∀ i, Finite (K i)] {w : ℕ} (hw : L.Bounded w t)
    {v : I → ℕ} (cheap : Cheap K v)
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

def enumerationCheapPacked : Cut.EnumerationPacked C q z gate True go (GI.CFSG.Scale.ledger * total v) :=
  let bound := h.cheapAccount B hb hg z L data hw cheap (A := Mixed.factor d k)
  Cut.EnumerationPacked.wrap hd (h.plain_cut.dispatch B hb hg z L data go models est price hd reach hl
    bound.1 bound.2 (fun _ => full))

end GI.Abelian.Preliminary.Cover.Chart.Valid
