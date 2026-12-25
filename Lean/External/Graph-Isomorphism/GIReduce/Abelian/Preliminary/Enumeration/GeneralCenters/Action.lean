module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Abelian.Preliminary.Quartic.GeneralCenters.Combine
public import GIReduce.Abelian.Preliminary.Enumeration.GeneralCenters.Ordinary
public import GIReduce.Abelian.Preliminary.Enumeration.Centers.Handler

@[expose] public section

/-!
# The general preliminary action after the top probe

A local matching fragment is the only stage supplied by the caller.
The two ordinary returns and all their ledger entries are constructed
here. The left test is unrestricted. The right test must be full over
the invisible kernel when the top probe is correct.
-/

namespace GI.Abelian.Preliminary.Cover.Chart.Valid

noncomputable section

open GI.Service GI.Faithful GI.Height GI.Faithful.Ordinary.Frame Subgroup
open GI.Faithful.Ordinary.Frame.Enumeration

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)
    (z : Test H) (L : C.Layout) (data : h.plain_cut.Geometry L)
    [∀ i, Finite (K i)] {w : ℕ} (hw : L.Bounded w t)
    (moves : Moves π e) (equiv : ∀ i j, Nonempty (K i ≃* K j))
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    {v : I → ℕ} (adm : ∀ i, Admissible (K i) (v i)) (pos : 1 ≤ total v)

universe i

variable {k : ℕ} {j : Internal d} {R : Ordinary.Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    (go : Mixed.Respond R T k X node)
    (budget : Mixed.Budget T k) (hd : 5 ≤ d)
    (reach : Mixed.Reached R k (state K v Q w n t))
    (hl : (Mixed.family R k X).label node = (state K v Q w n t).label)
    (hs : C.selected = true) {gate : Prop}
    (full : gate → listGroup C.invisible ≤ listGroup z.right.generators)
    (start : GeneralCenters.Start C z gate go (work T j) (calls T j))
    (hk : ((Mixed.family R k X).label node).kind = .preliminary)
    (hm : (Mixed.family R k X).mass node = total v)

def enumerationGeneralAction :
    GeneralCenters.Conditional go z gate n (GeneralCenters.reserve (work T j))
      (GeneralCenters.reserve (calls T j)) := by
  have geo : (h.cut moves equiv).Geometry L :=
    ⟨data.action,data.degree,data.linked,data.rows⟩
  let D := GeneralCenters.assemble B z gate go (total v) (work T j) (calls T j) h hs equiv hb
    start (fun y => GeneralCenters.enumerationOrdinary h B hb hg y L data hw moves equiv models est adm
      pos go budget hd reach hl hs)
    (fun p => (h.cut moves equiv).enumerationCenters B hb hg p L geo hw moves equiv models est adm
      go budget hd reach hl)
  exact GeneralCenters.finish B z gate go (total v) (work T j) (calls T j) h hs equiv hb
    moves full D hk hm

end

end GI.Abelian.Preliminary.Cover.Chart.Valid
