module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Reentry
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Paired
public import GIReduce.Abelian.Preliminary.Enumeration.Centers.Handler

@[expose] public section

/-!
# The center branch only calls a masked paired chart

Projection of the paired answer does not change the sequence of
visits. The branch without a selected center makes no recursive call.
-/

namespace GI.Abelian.Preliminary.Centers

noncomputable section

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.Faithful.Ordinary.Frame.Enumeration

universe i

variable {n t d k : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    (q : H →* G) (Z : Subgroup G) [Z.Normal]
    {Q : Subgroup (Perm t)} {I : Type} [DecidableEq I] (C : Cover.Chart H Q I n)
    (W : List H) (hw : listGroup W = Z.comap q)
    (B : List H) (p : GeneratorCoset (H × H))
    (hi : listGroup C.invisible = q.ker) (hb : listGroup B = ⊤)
    {j : Internal d} {R : Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    (go : Mixed.Respond R T k X node) {m : ℕ} {gate : Prop}

set_option maxHeartbeats 500000 in
theorem restore_clear (hd : 5 ≤ d) (he : C.denotedCenter q = Z)
    (r : Branch.Fragment go (Tables.Answer (Paired.carrier q Z))
      (fun a => True → (test q Z C W hw B p).Correct a) True m 0
      (T.totalWork.eval (Scales.mk d).F j.measure / 3)
      (T.totalCalls.eval (Scales.mk d).P j.measure / 3)) (f : R.ShortAnswers T.rules)
    (hp : Mixed.OrdinaryOnly X node (r.visits f)) :
    Mixed.OrdinaryOnly X node ((enumerationRestore q Z C W hw B p hi hb go hd he r (gate := gate)).visits f) := hp

end

end GI.Abelian.Preliminary.Centers

namespace GI.Abelian.Preliminary.Centers

noncomputable section

open GI.Service GI.Faithful GI.Tasks GI.Height GI.Faithful.Ordinary.Frame Subgroup

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Cover.Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Cut q π e C.relations)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)
    (p : GeneratorCoset (H × H))
    (L : C.Layout) (data : h.Geometry L)
    [∀ i, Finite (K i)] {w : ℕ} (hw : L.Bounded w t)
    (moves : Moves π e) (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal]
    (ha : ∀ i, Heavy.Accept (E i)) (hs : C.selected = true)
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

set_option maxHeartbeats 500000 in

theorem pairing_clear (f : R.ShortAnswers T.rules) (ok : L.Masked) :
    Mixed.OrdinaryOnly X node ((enumerationPairing h B hb hg p L data hw moves E ha hs models est adm go price hd reach hl
      (gate := gate)).visits f) := by
  let : (product π e (Direct.centers E)).Normal := moves.centers ha
  unfold enumerationPairing
  apply restore_clear
  apply Cover.Chart.Cut.dispatch_clear
  left
  exact Paired.masked q C π e E h.toValid _ _ L data.action _ ok

end

end GI.Abelian.Preliminary.Centers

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


theorem centers_clear (f : R.ShortAnswers T.rules) (ok : L.Masked) :
    Mixed.OrdinaryOnly X node ((h.enumerationCenters B hb hg p L data hw moves equiv models est adm go price hd reach hl
      (gate := gate)).visits f) := by
  unfold enumerationCenters
  split
  · rename_i hs
    let := h.toValid.selectedRows_characteristic hs equiv
    apply Centers.pairing_clear
    exact ok
  · exact Mixed.only_nil

end

end GI.Abelian.Preliminary.Cover.Chart.Cut
