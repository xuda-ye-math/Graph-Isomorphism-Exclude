module

public import GIReduce.Bound.LogSquared.Synchronized.Roster
public import Isomorphism.LogSquared.GuardRAM.Cases
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Attachment
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Empty

@[expose] public section

/-! # Synchronized charts preserve the point list in both directions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Synchronized
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Match
open GI.Abelian.Preliminary.Match.Motion GI.FiniteAlgebra.Transport Track Focused
universe v z
open GI.Service GI.Abelian.Types GI.Abelian.Types.Projection GI.Abelian.Types.Projection.Rows
variable {G I : Type} [Group G] {H : Subgroup G} {m w : ℕ}
    {Q : Subgroup (Equiv.Perm (Fin m))} {p : Projection H Q}
    (S : p.Rows I) [Fintype I] [AttachmentOrder I] (T : G →* Equiv.Perm (Fin w))


universe i

variable {S} (B : S.Roster) [DecidableEq I] [H.Normal]
    {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)] (D : S.Factors K)
    (hs : D.Supported T) (hr : ∀ i, listGroup B.hidden = (D.project i).ker)
    {V : Type} [Group V] (f : V →* S.group) (s : List V)
    (hs₀ : listGroup s = ⊤) (hf : Function.Surjective (S.outer.comp f))
    {d e n l u work calls : ℕ} {j : Internal d} {R : Frame j} {C : Rules}
    (main : GI.CFSG) (hd : 5 ≤ d) (P₀ : Early.Space R C l u n e)
    (tables : TablesAt R C l u n work calls) (a fee : ℕ)
    {localWork localCount : ℕ}
    (budget : returnCost j e a + fee + fee ≤ localWork)
    (room : Selected.cost (Early.degree j e) fee work ≤ localWork)
    (one : 1 ≤ localCount)
    (count : Route.count (Early.degree j e) (Early.degree j e) calls ≤ localCount)
    (hg : GammaHat d D.Ambient)
    (equiv : ∀ i j, Nonempty (K i ≃* K j)) (U : Numbered d m Q)
    {v : I → ℕ} (adm : ∀ i, GI.Abelian.Preliminary.Admissible (K i) (v i)) (pos : 1 ≤ total v)
    {X : Tariff.Auxiliary.{i}} {node : Track.Ticket R e ⊕ X.Job}
    (go : Track.Respond R e X C l u node)
    (reach : Track.Reaches R e (state K v Q w (m + Fintype.card I * w) m))
    (hl : (Track.family R e X).label node = (state K v Q w (m + Fintype.card I * w) m).label)
    (hmLocal : total v ≤ 2 * R.maxLog)
    (hm : (Track.family R e X).mass node = total v)
    (c : GeneratorCoset S.group) {gate : Prop} (hc : gate → c.solutions = S.solutions)

    (finish : Tables.Answer (S.numberRows T).range → (Track.family R e X).Reply node)
    (sound : gate → ∀ b, (B.test T f s c).Correct b → (Track.family R e X).Good node (finish b))

theorem only_run (ans : Inputs R C l u) :
    Stages.Only X node ((run T B D hs hr f s hs₀ hf main hd P₀ tables a fee budget room one
      count hg equiv U adm pos go reach hl hmLocal hm c hc finish sound).visits ans) := by
  unfold run
  apply only_cases
  · exact B.masked T
  · exact B.empty_clip T

end GI.LogSquared.Wide.Synchronized
end
