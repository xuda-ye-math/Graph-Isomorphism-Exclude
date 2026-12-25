module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Local
public import GIReduce.Abelian.Preliminary.Enumeration.Centers.Pairing
public import GIReduce.Abelian.Preliminary.Quartic.Centers.Selected

@[expose] public section

/-!
# The center stage of both preliminary scripts

Branch on the same computed selection as the chart. The large branch
re-enters the ordinary solver once on the doubled cover. Neither the
gate nor any claim about the input coset is tested by this handler.
-/

namespace GI.Abelian.Preliminary.Cover.Chart.Cut

noncomputable section

open GI.Service GI.Faithful GI.Tasks GI.Height GI.Faithful.Ordinary.Frame Subgroup

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Cut q π e C.relations)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)
    (p : GeneratorCoset (H × H))
    (L : C.Layout) (data : h.Geometry L)
    [∀ i, Finite (K i)] {w : ℕ} (hw : L.Bounded w t)
    (moves : Moves π e) (equiv : ∀ i j, Nonempty (K i ≃* K j))
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    {v : I → ℕ} (adm : ∀ i, Admissible (K i) (v i))

universe i

variable {k : ℕ} {j : Internal d} {R : Ordinary.Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    (go : Mixed.Respond R T k X node)
    (price : Mixed.Budget T k) (hd : 5 ≤ d)
    (reach : Mixed.Reached R k (state K v Q w n t))
    (hl : (Mixed.family R k X).label node = (state K v Q w n t).label)
    {gate : Prop}

def enumerationCenters :
    Branch.Fragment go (Tables.Answer (H × H)) (C.gated q gate (.centers p)) True
      (GI.CFSG.Scale.ledger * total v) 0 (Enumeration.work T j / 3) (Enumeration.calls T j / 3) :=
  if hs : C.selected = true then
    letI := h.toValid.selectedRows_characteristic hs equiv
    Centers.enumerationPairing h B hb hg p L data hw moves h.toValid.selectedRows
      (h.toValid.selectedRows_accepted hs equiv) hs models est adm go price hd reach hl
  else Centers.enumerationSkip q C p go hs

end

end GI.Abelian.Preliminary.Cover.Chart.Cut
