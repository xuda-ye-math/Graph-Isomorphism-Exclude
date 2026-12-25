module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Abelian.Types.Ordinary.Enumeration.Continuation
public import GIReduce.Abelian.Preliminary.Enumeration.Centers.Handler
public import GIReduce.Abelian.Preliminary.Quartic.Match.First

@[expose] public section

/-!
# Two ordinary returns from a preliminary chart

On a selected chart the center test re-enters the same mixed family
on paired points. The two return calls have distinct fourth-power
charges. Only the initial matching computation is local.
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

def enumerationWithMatching
    (start : C.FirstStep q gate go (work T j) (calls T j) (C.firstTest r M)) :
    C.pairedHandlers r M q gate go (total v) (work T j) (calls T j) :=
  h.enumerationContinueChart B hb hg L data hw moves equiv models est adm pos go price hd reach hl
    r M full (C.firstTest r M) (C.first_occurs r M) start
    (fun p => h.enumerationCenters B hb hg p L data hw moves equiv models est adm go price hd reach hl)

end GI.Abelian.Preliminary.Cover.Chart.Cut
