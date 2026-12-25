module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Returns
public import GIReduce.Bound.Enumeration.Ordinary.Matching
public import GIReduce.Abelian.Preliminary.Enumeration.GeneralPair.AllCases

@[expose] public section

/-!
# All cases of an attachment test

A selected chart has three potential stages. Its local matching
stage makes no calls. The ordinary and center stages use different
paired layouts. The two unselected cases are single-stage tests.
-/

namespace GI.Abelian.Preliminary.GeneralCenters

open GI.Service GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe i

variable {n t d : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    {Q : Subgroup (Perm t)} {I : Type} [DecidableEq I]
    (C : Cover.Chart H Q I n) (q : H →* G) (π : G →* Q) (B : List H)
    (z : Test H) (gate : Prop) {j : Internal d} {R : Frame j} {c : Rules}
    {k : ℕ} {X : Tariff.Auxiliary.{i}} {x : Mixed.Ticket R k ⊕ X.Job}
    (go : (Mixed.family R k X).Calls (fun y : R.Request c => y.val.Reply) x)
    (m work calls : ℕ)

variable {C q π} {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)] [Fintype I]
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e) (hs : C.selected = true)
    (equiv : ∀ i j, Nonempty (K i ≃* K j)) (hb : listGroup B = ⊤)

theorem finish_clear (moves : Moves π e)
    (full : gate → listGroup C.invisible ≤ listGroup z.right.generators)
    (D : Controller go (script C B z) (good C q gate) (GI.CFSG.Scale.ledger * m) work calls)
    (hk : ((Mixed.family R k X).label x).kind = .preliminary) (hm : (Mixed.family R k X).mass x = m)
    (f : R.ShortAnswers c) (hp : ∀ s, Mixed.OrdinaryOnly X x ((D.piece s).visits f)) :
    Mixed.OrdinaryOnly X x ((finish B z gate go m work calls h hs equiv hb moves full D hk hm).visits f) := by
  intro y hy
  obtain ⟨s,_,hsy⟩ := List.mem_flatMap.mp hy
  exact hp s y hsy

end GI.Abelian.Preliminary.GeneralCenters

namespace GI.Abelian.Preliminary.GeneralPair

open GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Enumeration GeneralCenters

universe i

variable {n d k : ℕ} {H Q I G : Type} [Group H] [Group Q] [Group G] [DecidableEq H]
    [DecidableEq I] {C : Cover.Chart H Q I n} {q : H →* G} {z : Test H}
    {gate : Prop} {j : Internal d} {R : Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    {go : Mixed.Respond R T k X node} {m : ℕ}


theorem single_clear (p : Cover.Chart.Cut.EnumerationPacked C q z gate True go (GI.CFSG.Scale.ledger * m))
    (hk : ((Mixed.family R k X).label node).kind = .preliminary)
    (hm : (Mixed.family R k X).mass node = m) (f : R.ShortAnswers T.rules)
    (hp : Mixed.OrdinaryOnly X node (p.fragment.visits f)) :
    Mixed.OrdinaryOnly X node ((enumerationSingle p hk hm).visits f) := hp

end GI.Abelian.Preliminary.GeneralPair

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


set_option maxHeartbeats 500000 in

theorem generalAction_clear (f : R.ShortAnswers T.rules) (ok : L.Masked) (empty : C.EmptyClip)
    (hstart : Mixed.OrdinaryOnly X node (start.visits f)) :
    Mixed.OrdinaryOnly X node ((h.enumerationGeneralAction B hb hg z L data hw moves equiv models est adm pos go budget hd reach
      hl hs full start hk hm).visits f) := by
  unfold enumerationGeneralAction
  apply GeneralCenters.finish_clear
  intro s
  cases s with
  | matching y => exact hstart
  | ordinary y =>
    exact GeneralCenters.ordinary_clear (gate := gate) h B hb hg y L data hw moves equiv models est adm
      pos go budget hd reach hl hs f ok empty
  | centers p =>
    exact (h.cut moves equiv).centers_clear (gate := gate) B hb hg p L
      ⟨data.action,data.degree,data.linked,data.rows⟩ hw moves equiv models est adm
      go budget hd reach hl f ok

end
end GI.Abelian.Preliminary.Cover.Chart.Valid

namespace GI.Abelian.Preliminary.Cover.Chart.Valid

open GI.Service GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Enumeration

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)
    (z : Test H) (L : C.Layout)
    (action : C.view.ρ.toPerm = H.subtype) (degree : t ≤ n) (linked : L.Linked h)
    [∀ i, Finite (K i)] {w : ℕ} (hw : L.Bounded w t)
    (moves : Moves π e) (hp : Function.Surjective π)
    (equiv : ∀ i j, Nonempty (K i ≃* K j)) (U : Numbered d t Q)

universe i

variable {k b : ℕ} {hd : 5 ≤ d} {j : Internal d} {R : Frame j} {T : Raised.Plan}
    {r : Rules} (S : Core T hd b) (budget : Bounds T k (lateTable T) r)
    (hlarge : 126 ≤ T.a)
    {v : I → ℕ} (adm : ∀ i, Admissible (K i) (v i)) (pos : 1 ≤ total v)
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    (go : Mixed.Respond R T k X node)
    (reach : Mixed.Reached R k (state K v Q w n t))
    (hl : (Mixed.family R k X).label node = (state K v Q w n t).label)
    (hmLocal : total v ≤ 2 * R.maxLog)
    {gate : Prop} (full : gate → listGroup C.invisible ≤ listGroup z.right.generators)
    (normalized : gate → (Match.side q z.left).map π = (Match.side q z.right).map π ∧
      z.left.rep = 1 ∧ π (q z.right.rep) = 1)
    (hm : (Mixed.family R k X).mass node = total v)


set_option maxHeartbeats 500000 in

theorem selectedAction_clear (rows : ∀ i, Nontrivial (K i)) (hs : C.selected = true)
    (f : R.ShortAnswers T.rules) (ok : L.Masked) (empty : C.EmptyClip) :
    Mixed.OrdinaryOnly X node ((h.enumerationSelectedAction B hb hg z L action degree linked hw moves hp equiv U S budget hlarge
      adm pos go reach hl hmLocal full normalized hm rows hs).visits f) := by
  unfold enumerationSelectedAction
  apply generalAction_clear
  · exact ok
  · exact empty
  rw [GeneralPair.enumerationReached_visits C z q gate go h moves hp equiv rows hg U S budget hlarge
    adm reach hmLocal hs normalized f]
  exact Mixed.only_nil

theorem allCases_clear (f : R.ShortAnswers T.rules) (ok : L.Masked) (empty : C.EmptyClip) :
    Mixed.OrdinaryOnly X node ((h.enumerationAllCases B hb hg z L action degree linked hw moves hp equiv U S budget hlarge
      adm pos go reach hl hmLocal full normalized hm).visits f) := by
  unfold enumerationAllCases
  split
  · apply GeneralPair.single_clear
    apply trivialPacked_clear
  split
  · apply selectedAction_clear
    · exact ok
    · exact empty
  apply GeneralPair.single_clear
  apply cheapPacked_clear
  exact ok

end GI.Abelian.Preliminary.Cover.Chart.Valid
