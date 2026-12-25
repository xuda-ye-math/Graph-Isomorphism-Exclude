module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Layout
public import GIReduce.Bound.Enumeration.Ordinary.Chart.Packed

@[expose] public section

/-!
# Preserving the ordinary lift invariant along a recorded call

A branch is clear when all of its ordinary children have exact row
lifts. No assumption is made about auxiliary children. A route that
reaches the small-input algorithm records no child. Otherwise it uses
the given frame itself, whose mass must be strictly positive.
-/

namespace GI.Faithful.Ordinary.Frame.Mixed

noncomputable section

open GI.Bound GI.Tasks GI.Height GI.Faithful.Ordinary

universe i

variable {d k : ℕ} {j u : Internal d} {R : Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Ticket R k ⊕ X.Job} {y : State}
    (go : Respond R T k X node)
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (price : Budget T k) (hd : 5 ≤ d)
    (reach : Reached R k y) (hl : (family R k X).label node = y.label)
    (F : Frame u) (he : F.Exact) (hc : u.Compact)
    (edge : Edge d (factor d k) y (ordinary F))


def Clear (X : Tariff.Auxiliary.{i}) (node : Ticket R k ⊕ X.Job)
    (l : List ((family R k X).Child node)) : Prop :=
  ∀ w ∈ l, Sum.elim (fun y : Ticket R k => GI.RAM.FrameTable.Pointwise y.frame)
    (fun _ => True) ((family R k X).next node w)

theorem clear_nil : Clear X node [] := fun _ hw => (List.not_mem_nil hw).elim

theorem Clear.append {s t : List ((family R k X).Child node)}
    (a : Clear X node s) (b : Clear X node t) : Clear X node (s ++ t) := by
  intro w hw
  exact (List.mem_append.mp hw).elim (a w) (b w)

theorem clear_flatMap {α : Type*} {s : List α} {v : α → List ((family R k X).Child node)}
    (h : ∀ z ∈ s, Clear X node (v z)) : Clear X node (s.flatMap v) := by
  intro w hw
  obtain ⟨z,hz,hw⟩ := List.mem_flatMap.mp hw
  exact h z hz w hw

/-- The chart controller only produces ordinary children. -/
def OrdinaryOnly (X : Tariff.Auxiliary.{i}) (node : Ticket R k ⊕ X.Job)
    (l : List ((family R k X).Child node)) : Prop :=
  ∀ w ∈ l, Sum.elim (fun y : Ticket R k => GI.RAM.FrameTable.Pointwise y.frame)
    (fun _ => False) ((family R k X).next node w)

theorem only_nil : OrdinaryOnly X node [] := fun _ hw => (List.not_mem_nil hw).elim

theorem OrdinaryOnly.clear {l : List ((family R k X).Child node)}
    (h : OrdinaryOnly X node l) : Clear X node l := by
  intro w hw
  have ha := h w hw
  cases he : (family R k X).next node w with
  | inl y => rw [he] at ha; exact ha
  | inr x => exact True.intro

theorem reentry_clear (f : R.ShortAnswers T.rules)
    (ok : GI.RAM.FrameTable.Pointwise F ∨ F.taskMass = 0) :
    OrdinaryOnly X node ((reentry go models est price hd reach hl F he hc edge).visits f) := by
  let scope : R.Raised F T.domain T.depth :=
    Reached.raised models est price (.extend reach edge) (.inr hc)
  let port := fun hn : ¬F.Reached hd =>
    resumePort node reach hl F he (F.unfinished_mass hd hn) hc edge
  change OrdinaryOnly X node
    ((Raised.route go scope (T.grant j) F hd le_rfl (ownTicket u T.a) port).visits f)
  unfold Raised.route
  split
  · exact only_nil
  · rename_i hn
    intro w hw
    change w ∈ [(port hn).child] at hw
    rw [List.mem_singleton] at hw
    subst w
    exact ok.resolve_right (F.unfinished_mass hd hn).ne'

end

end GI.Faithful.Ordinary.Frame.Mixed

namespace GI.Abelian.Preliminary.Cover.Chart.Cut

noncomputable section

open GI.Service GI.Faithful Subgroup

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} {N : List H} (h : C.Cut q π e N)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G) (z : Test H)

open GI.Bound GI.Tasks GI.Height GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe i

variable [Fintype I] [DecidableEq I] (L : C.Layout) (data : h.Geometry L)
    {k : ℕ} {j : Internal d} {R : Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job} {y : Mixed.State}
    (go : Mixed.Respond R T k X node)
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (price : Mixed.Budget T k) (hd : 5 ≤ d)
    (reach : Mixed.Reached R k y) (hl : (Mixed.family R k X).label node = y.label)
    {m : ℕ} (hm : (h.frame B hb hg z L data).taskMass ≤ m)
    (edge : Mixed.Edge d (Mixed.factor d k) y (Mixed.ordinary (h.frame B hb hg z L data)))
    {guard gate : Prop} (full : guard → gate → listGroup N ≤ listGroup z.right.generators)


theorem dispatch_clear (f : R.ShortAnswers T.rules)
    (ok : L.Masked ∨ (h.frame B hb hg z L data).taskMass = 0) :
    Mixed.OrdinaryOnly X node ((h.dispatch B hb hg z L data go models est price hd reach hl hm edge full).visits f) :=
  Mixed.reentry_clear go models est price hd reach hl (h.frame B hb hg z L data)
    (h.frame_exact B hb hg z L data) (h.job_compact B hb hg z) edge f
    (ok.imp_left (h.frame_pointwise B hb hg z L data))

end

end GI.Abelian.Preliminary.Cover.Chart.Cut
