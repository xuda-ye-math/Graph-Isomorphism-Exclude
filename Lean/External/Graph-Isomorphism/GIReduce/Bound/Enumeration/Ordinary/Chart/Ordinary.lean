module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Local
public import GIReduce.Bound.Enumeration.Ordinary.Chart.Packed
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Edge
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Trace

@[expose] public section

/-!
# Ordinary stage of a preliminary chart

Both choices of denominator feed the same compressed return. Only the
right-input argument depends on earlier answers. Its trace certificate
is available independently of the correctness of those answers.
-/

namespace GI.Abelian.Preliminary.Cover.Chart.Cut

noncomputable section

open GI.Service GI.Faithful Subgroup

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Cut q π e C.relations)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G) (z : Test H)

open GI.Height GI.Faithful.Ordinary.Frame

variable (L : C.Layout)
    (data : h.Geometry L)
    [∀ i, Finite (K i)] {w : ℕ} (hw : L.Bounded w t)
    (moves : Moves π e) (equiv : ∀ i j, Nonempty (K i ≃* K j))
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    {v : I → ℕ} (adm : ∀ i, Admissible (K i) (v i)) (pos : 1 ≤ total v)

universe i

variable {k : ℕ} {j : Internal d} {R : Ordinary.Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    (go : Mixed.Respond R T k X node)
    (price : Mixed.Budget T k) (hd : 5 ≤ d)
    (reach : Mixed.Reached R k (state K v Q w n t))
    (hl : (Mixed.family R k X).label node = (state K v Q w n t).label)
    {guard gate : Prop}
    (full : guard → gate → listGroup C.relations ≤ listGroup z.right.generators)

def enumerationOrdinary : EnumerationPacked C q z gate guard go (GI.CFSG.Scale.ledger * total v) :=
  let bound := h.account B hb hg z L data hw rfl moves equiv models est adm pos
    (A := Mixed.factor d k)
  EnumerationPacked.wrap hd (h.dispatch B hb hg z L data go models est price hd reach hl
    bound.1 bound.2 full)

end

end GI.Abelian.Preliminary.Cover.Chart.Cut
