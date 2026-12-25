module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Pullback
public import GIReduce.Bound.LogSquared.Synchronized.Cases

@[expose] public section

/-!
# Comparison at the stabilizer images after a successful projection
-/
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

def run : After go gate (3*localWork) (3*localCount) := by
  let h := B.valid T D hs hr
  refine casesOfChart h (B.chartGens T) (B.chartGens_eq T) hg (B.test T f s c)
    (B.layout T) (B.chart_view T) (Nat.le_add_right _ _) (B.linked T D hs hr) (B.bounded T)
    D.moves equiv main adm pos go P₀.reserve hd reach hl a fee budget one
    (fun hv => B.right_full T D hs hr f s c (hc hv)) hm finish sound ?_
  intro rows selected
  exact (first (B.chart T) (B.test T f s c) _ gate go h D.moves D.top_onto equiv rows hg U
    (B.chartGens T) (B.chartGens_eq T) adm main reach P₀ tables fee pos hmLocal
    (fun _ => B.common T D hs hr f s c hs₀ hf) selected).price room count

end GI.LogSquared.Wide.Synchronized
end
