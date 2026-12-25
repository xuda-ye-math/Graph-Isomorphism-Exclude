module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Centers
public import GIReduce.Abelian.Types.Ordinary.Quartic.PaidFirst
public import GIReduce.Abelian.Types.Ordinary.Enumeration.Return

@[expose] public section

/-!
# All three stages of a preliminary chart preserve ordinary lifts

The first, local stage has zero available mass and therefore no
children. The other stages use either the original mask or its
synchronized pair. Compaction of the answer does not alter visits.
-/

namespace GI.Abelian.Preliminary.Cover.Chart.Cut

noncomputable section

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.Faithful.Ordinary.Frame.Enumeration

universe i

variable {n d k : ℕ} {H Q I G : Type} [Group H] [Group Q] [Group G] [DecidableEq H]
    [DecidableEq I] (C : Chart H Q I n) (q : H →* G) (z : Test H)
    (gate guard : Prop) {j : Internal d} {R : Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    (go : Mixed.Respond R T k X node) (m : ℕ)

namespace Packed

variable {C q z gate guard go m}

set_option maxHeartbeats 500000 in
theorem wrap_clear (hd : 5 ≤ d)
    (p : Branch.Fragment go (Tables.Answer H) (fun a => gate → z.Correct a) guard m 0
      (T.totalWork.eval (Scales.mk d).F j.measure / 3)
      (T.totalCalls.eval (Scales.mk d).P j.measure / 3))
    (f : R.ShortAnswers T.rules) (hp : Mixed.OrdinaryOnly X node (p.visits f)) :
    Mixed.OrdinaryOnly X node ((EnumerationPacked.wrap (C := C) (q := q) hd p).fragment.visits f) := hp

end Packed

end

end GI.Abelian.Preliminary.Cover.Chart.Cut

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


theorem ordinary_clear (f : R.ShortAnswers T.rules) (ok : L.Masked) :
    Mixed.OrdinaryOnly X node ((h.enumerationOrdinary B hb hg z L data hw moves equiv models est adm pos
      go price hd reach hl full).fragment.visits f) := by
  unfold enumerationOrdinary
  apply Packed.wrap_clear
  apply dispatch_clear
  exact Or.inl ok

end

end GI.Abelian.Preliminary.Cover.Chart.Cut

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


omit [Fintype I] in
theorem firstStep_clear (start : C.FirstStep q gate go (work T j) (calls T j) (C.firstTest r M))
    (f : R.ShortAnswers T.rules) (z : Test H) :
    Mixed.OrdinaryOnly X node ((C.firstOnChart q gate go (work T j) (calls T j) (C.firstTest r M)
      start z).visits f) := by
  unfold firstOnChart
  split
  · rename_i hx
    change Mixed.OrdinaryOnly X node ((start hx).visits f)
    rw [(start hx).visits_zero trivial f]
    exact Mixed.only_nil
  · exact Mixed.only_nil

set_option maxHeartbeats 500000 in
theorem withMatching_clear
    (start : C.FirstStep q gate go (work T j) (calls T j) (C.firstTest r M))
    (f : R.ShortAnswers T.rules) (ok : L.Masked) (s : Stage H H H) :
    Mixed.OrdinaryOnly X node (((h.enumerationWithMatching B hb hg L data hw moves equiv models est adm pos
      go price hd reach hl r M full start).piece s).visits f) := by
  cases s with
  | matching z =>
    exact firstStep_clear go r M start f z
  | ordinary z =>
    exact h.ordinary_clear B hb hg z L data hw moves equiv models est adm pos go price hd reach hl
      (guard := C.stageGuard gate (C.firstTest r M) (.ordinary z)) (gate := gate) (fun a => a) f ok
  | centers z =>
    exact h.centers_clear B hb hg z L data hw moves equiv models est adm go price hd reach hl
      (gate := gate) f ok

end GI.Abelian.Preliminary.Cover.Chart.Cut
