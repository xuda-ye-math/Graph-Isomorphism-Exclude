module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.General
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Matching
public import GIReduce.Abelian.Types.Ordinary.Enumeration.Trivial
public import GIReduce.Abelian.Types.Ordinary.Enumeration.Cheap
public import GIReduce.Abelian.Preliminary.Enumeration.GeneralCenters.Ordinary

@[expose] public section

/-!
# Ordinary calls in the attachment comparison

If all factors disappear, the frame has mass zero and cannot be a
recursive ticket. This avoids asserting a pointwise property on the
erased layout. A cheap return preserves the original layout. A paired
return instead uses the two disjoint copies of the original rows.
-/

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


theorem trivialPacked_clear (f : R.ShortAnswers T.rules) :
    Mixed.OrdinaryOnly X node ((h.enumerationTrivialPacked B hb hg z action degree small models est go price hd
      reach hl full).fragment.visits f) := by
  unfold enumerationTrivialPacked
  apply Cut.Packed.wrap_clear
  apply Cut.dispatch_clear
  right
  exact (h.trivialAccount B hb hg z action degree small (v := v) (w := w)
    (A := Mixed.factor d k)).1

end GI.Abelian.Preliminary.Cover.Chart.Valid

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


theorem cheapPacked_clear (f : R.ShortAnswers T.rules) (ok : L.Masked) :
    Mixed.OrdinaryOnly X node ((h.enumerationCheapPacked B hb hg z L data hw cheap models est go price hd
      reach hl full).fragment.visits f) := by
  unfold enumerationCheapPacked
  apply Cut.Packed.wrap_clear
  apply Cut.dispatch_clear
  exact Or.inl ok

end GI.Abelian.Preliminary.Cover.Chart.Valid

namespace GI.Abelian.Preliminary.GeneralCenters

noncomputable section

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.Faithful.Ordinary.Frame.Enumeration

universe i

variable {n t d k : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    (q : H →* G) (Z : Subgroup G) [Z.Normal]
    {Q : Subgroup (Perm t)} {I : Type} (C : Cover.Chart H Q I n)
    (W : List H) (hw : listGroup W = Z.comap q)
    (L : List H) (y : Test (H × H))
    {j : Internal d} {R : Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    (go : Mixed.Respond R T k X node) {m : ℕ} {gate : Prop}

set_option maxHeartbeats 500000 in
theorem restore_clear (hd : 5 ≤ d)
    (r : Branch.Fragment go (Tables.Answer (Paired.carrier q Z))
      (fun a => True → (test q Z C W hw y).Correct a) (Ready q Z L y) m 0
      (T.totalWork.eval (Scales.mk d).F j.measure / 3)
      (T.totalCalls.eval (Scales.mk d).P j.measure / 3))
    (f : R.ShortAnswers T.rules) (hr : Mixed.OrdinaryOnly X node (r.visits f)) :
    Mixed.OrdinaryOnly X node ((enumerationRestore (gate := gate) q Z C W hw L y go hd r).visits f) := hr

end
end GI.Abelian.Preliminary.GeneralCenters

namespace GI.Abelian.Preliminary.GeneralCenters

noncomputable section

open GI.Service GI.Faithful GI.Tasks GI.Height GI.Faithful.Ordinary.Frame Subgroup

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Cover.Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)
    (y : Test (H × H)) (L : C.Layout) (data : h.plain_cut.Geometry L)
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


set_option maxHeartbeats 500000 in

theorem ordinary_clear (f : R.ShortAnswers T.rules) (ok : L.Masked) (empty : C.EmptyClip) :
    Mixed.OrdinaryOnly X node ((enumerationOrdinary (gate := gate) h B hb hg y L data hw moves equiv models est adm pos
      go budget hd reach hl hs).visits f) := by
  let _ := h.selectedRows_characteristic hs equiv
  let _ := moves.accepted (h.selectedRows_accepted hs equiv)
  unfold enumerationOrdinary
  apply restore_clear
  apply Cover.Chart.Cut.dispatch_clear
  left
  exact GeneralPair.masked q C π e h _ L data.action ok empty

end
end GI.Abelian.Preliminary.GeneralCenters
