module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Abelian.Types.Ordinary.Quartic.Assemble
public import GIReduce.Bound.Enumeration.Ordinary.Chart.Ordinary

@[expose] public section

/-!
# Returning an ordinary stage to the reached mixed family

The ordinary branch uses the same cut on both selected and cheap
charts. In both cases the right denominator condition follows from
the trace and the full initial right subgroup.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart.Cut

open GI.Service GI.Faithful GI.Height GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Cut q π e C.relations)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)
    (L : C.Layout) (data : h.Geometry L)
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
    (r : Request H) (M : Lifts C.top r.left) {gate : Prop}
    (full : gate → r.Full q)

variable (first : Test H)
    (occurs : ∀ (f : ∀ s : Stage H H H, s.Reply) z, .matching z ∈ (C.transcript r M).requests f →
      C.selected = true ∧ z = first)

def enumerationContinueChart (start : C.FirstStep q gate go (work T j) (calls T j) first)
    (last : C.LastStep q gate go (total v) (work T j) (calls T j)) :
    C.pairedHandlers r M q gate go (total v) (work T j) (calls T j) :=
  C.assemble r M q gate go (total v) (work T j) (calls T j) first h.toValid full occurs start
    (fun z =>
      (h.enumerationOrdinary B hb hg z L data hw moves equiv models est adm pos go price hd reach hl
        (guard := C.stageGuard gate first (.ordinary z)) (gate := gate) (fun a => a)).fragment)
    last

end GI.Abelian.Preliminary.Cover.Chart.Cut
