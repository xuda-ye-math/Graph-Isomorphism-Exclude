module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Pullback
public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.AllCases

@[expose] public section

/-!
# Running the preliminary comparison in the mixed family

The first side is only assumed to surject onto the joint top. In
particular its kernel may have proper coordinate images. The selected
branch compares paired lifts, and the last two tests use ordinary
children of the actual mixed task.
-/

noncomputable section

namespace GI.Abelian.Types.Projection.Rows

open GI.Abelian.Preliminary GI.Faithful

variable {G I : Type} [Group G] {H : Subgroup G} {m w : ℕ}
    {Q : Subgroup (Equiv.Perm (Fin m))} {p : Projection H Q}
    (S : p.Rows I) [Fintype I] [AttachmentOrder I] (T : G →* Equiv.Perm (Fin w))

namespace Roster

open GI.Service GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Quartic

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

def run : GeneralCenters.Conditional go (B.test T f s c) gate (m + Fintype.card I * w)
    (GeneralCenters.reserve (work t j)) (GeneralCenters.reserve (calls t j)) :=
  (B.valid T D hs hr).allCases (B.chartGens T) (B.chartGens_eq T) hg (B.test T f s c)
    (B.layout T) (B.chart_view T) (Nat.le_add_right _ _) (B.linked T D hs hr) (B.bounded T)
    D.moves D.top_onto equiv U core budget large adm pos go reach hl hmLocal
    (fun h => B.right_full T D hs hr f s c (hc h))
    (fun _ => B.common T D hs hr f s c hs₀ hf) hm

end Roster

end GI.Abelian.Types.Projection.Rows

