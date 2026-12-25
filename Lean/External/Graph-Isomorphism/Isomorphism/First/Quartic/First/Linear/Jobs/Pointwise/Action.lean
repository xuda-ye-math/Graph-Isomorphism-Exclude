module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Cases
public import GIReduce.Bound.Enumeration.Ordinary.Attachment

@[expose] public section

/-!
# Ordinary visits of a synchronized attachment

The projected test has no mixed calls. If both the gate and the
projection succeed, all recorded children belong to the numbered
comparison. Every such comparison provides a singleton and an
empty mask.
-/

namespace GI.Abelian.Types.Projection.Rows

open GI.Abelian.Preliminary GI.Faithful

variable {G I : Type} [Group G] {H : Subgroup G} {m w : ℕ}
    {Q : Subgroup (Equiv.Perm (Fin m))} {p : Projection H Q}
    (S : p.Rows I) [Fintype I] [AttachmentOrder I] (T : G →* Equiv.Perm (Fin w))

namespace Roster

open GI.Service GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Enumeration

universe i

variable {S} (B : S.Roster) [DecidableEq I] [H.Normal]
    {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)] (D : S.Factors K)
    (hs : D.Supported T) (hr : ∀ i, listGroup B.hidden = (D.project i).ker)
    {V : Type} [Group V] (f : V →* S.group) (s : List V)
    (hs₀ : listGroup s = ⊤) (hf : Function.Surjective (S.outer.comp f))
    {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    {q : Rules} (core : Core t hd k) (budget : Bounds t e (lateTable t) q)
    (large : 126 ≤ t.a) (hg : GammaHat d D.Ambient)
    (equiv : ∀ i j, Nonempty (K i ≃* K j)) (U : Numbered d m Q)
    {v : I → ℕ} (adm : ∀ i, Admissible (K i) (v i)) (pos : 1 ≤ total v)
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R e ⊕ X.Job}
    (go : Mixed.Respond R t e X node)
    (reach : Mixed.Reached R e (state K v Q w (m + Fintype.card I * w) m))
    (hl : (Mixed.family R e X).label node = (state K v Q w (m + Fintype.card I * w) m).label)
    (hmLocal : total v ≤ 2 * R.maxLog)
    (hm : (Mixed.family R e X).mass node = total v)
    (c : GeneratorCoset S.group) {gate : Prop} (hc : gate → c.solutions = S.solutions)


set_option maxHeartbeats 500000 in

theorem run_clear (g : R.ShortAnswers t.rules) :
    Mixed.OrdinaryOnly X node ((B.enumerationRun T D hs hr f s hs₀ hf core budget large hg equiv U adm pos go
      reach hl hmLocal hm c hc).visits g) := by
  unfold enumerationRun
  apply GI.Abelian.Preliminary.Cover.Chart.Valid.allCases_clear
  · exact B.masked T
  · exact B.empty_clip T

end Roster
end GI.Abelian.Types.Projection.Rows

namespace GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment

open GI.Tasks GI.Abelian.Preliminary GI.FiniteAlgebra.Transport

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    {q : Rules} (a : GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment R t e)

variable (S : Core t hd k) (budget : Bounds t e (lateTable t) q)
    (large : 126 ≤ t.a) (small : total a.weights ≤ 2 * R.maxLog)
    (go : a.Callback hd k) (h : a.gate)

variable (c : GeneratorCoset (a.parent.problem.visible a.system).range)


local notation "Jobs" => extended R t e hd k (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e)

set_option maxHeartbeats 500000 in
theorem compare_clear (f : R.ShortAnswers t.rules) :
    Mixed.OrdinaryOnly (Jobs) (.inr (.inr (.inr a))) ((a.compare S budget large small go h c).visits f) := by
  unfold compare
  apply GI.Abelian.Types.Projection.Rows.Roster.run_clear

theorem afterProjection_clear (z : a.Projected) (f : R.ShortAnswers t.rules) :
    Mixed.OrdinaryOnly (Jobs) (.inr (.inr (.inr a)))
      ((a.afterProjection S budget large small go h z).visits f) := by
  cases z with
  | none => exact Mixed.only_nil
  | some b => exact a.compare_clear S budget large small go h b f

theorem action_clear (f : R.ShortAnswers t.rules) :
    Mixed.OrdinaryOnly (Jobs) (.inr (.inr (.inr a))) ((a.action S budget large small go).visits f) := by
  unfold action
  split
  · rename_i hg
    exact a.afterProjection_clear S budget large small go hg
      ((a.projectedProgram S budget hg).run f) f
  · exact Mixed.only_nil

theorem actions_clear (R : Frame j) (S : Core t hd k) (budget : Bounds t e (lateTable t) q)
    (large : 126 ≤ t.a)
    (localBound : ∀ a : GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment R t e, total a.weights ≤ 2 * R.maxLog)
    (a : GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment R t e) (go : a.Callback hd k) (f : R.ShortAnswers t.rules) :
    Mixed.OrdinaryOnly (extended R t e hd k (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e)) (.inr (.inr (.inr a)))
      ((actions R S budget large localBound a go).visits f) :=
  a.action_clear S budget large (localBound a) go f

end GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment
