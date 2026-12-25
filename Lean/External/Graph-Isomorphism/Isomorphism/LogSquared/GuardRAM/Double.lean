module

public import GIReduce.Bound.LogSquared.Synchronized.Paired
public import Isomorphism.LogSquared.GuardRAM.Handler
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.General

@[expose] public section

/-! # Both halves of a synchronized return preserve the point list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Synchronized
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Match
open GI.Abelian.Preliminary.Match.Motion GI.FiniteAlgebra.Transport Track Focused
universe v z
open GI.Service GI.Height Subgroup GI.Abelian.Preliminary.GeneralCenters
variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Cover.Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)
    (y : Test (H × H)) (L : C.Layout) (data : h.plain_cut.Geometry L)
    [∀ i, Finite (K i)] {w : ℕ} (hw : L.Bounded w t)
    (moves : Moves π e) (equiv : ∀ i j, Nonempty (K i ≃* K j))
    (main : GI.CFSG)
    {v : I → ℕ} (adm : ∀ i, GI.Abelian.Preliminary.Admissible (K i) (v i)) (pos : 1 ≤ total v)

universe i

variable {k : ℕ} {j : Internal d} {R : Ordinary.Frame j} {c : Rules} {l u : ℕ}
    {X : Tariff.Auxiliary.{i}} {node : Track.Ticket R k ⊕ X.Job}
    (go : Track.Respond R k X c l u node)
    (r : Track.Reserve R k c u) (hd : 5 ≤ d)
    (reach : Track.Reaches R k (state K v Q w n t))
    (hl : (Track.family R k X).label node = (state K v Q w n t).label)
    (hs : C.selected = true) {gate : Prop}

set_option maxHeartbeats 1450000 in
theorem only_double (a fee : ℕ) (f : Inputs R c l u) (mask : L.Masked) (empty : C.EmptyClip) :
    Stages.Only X node ((pairedReturn h B hb hg y L data hw moves equiv main adm pos
      go r hd reach hl hs (gate := gate) a fee).visits f) := by
  let E := h.selectedRows
  let := h.selectedRows_characteristic hs equiv
  have ha := h.selectedRows_accepted hs equiv
  let := moves.accepted ha
  have hW : listGroup C.roots = π.ker.comap q := by
    rw [C.generated,h.top,MonoidHom.comap_ker]
  have hN := h.residual_eq ha
  let D := GeneralPair.cut q C π e E h hW C.residual hN
  let L' := GeneralPair.layout q C π h.top hW L data.action
  have geo : D.Geometry L' := GeneralPair.geometry q C π e E h hW C.residual hN L
    data.action data.degree data.linked data.rows
  have width := GeneralPair.width q C π h.top hW L data.action hw
  let B' := Paired.generators q π.ker C C.roots hW B
  have hb' := Paired.generated q π.ker C C.roots hW B hb
  have hg' : GammaHat d (Double.Fiber π) := (Wreath.product_class hg hg).subgroup _
  let u := test q π.ker C C.roots hW y
  have he := GeneralPair.denominator q C π e E hW C.residual hN
  have bound := account E ha main.factors adm D he B' hb' hg' u L' geo width main.outer_estimates pos
    (A := Track.weight d k)
  have pair_mask : L'.Masked :=
    GeneralPair.masked q C π e h hW L data.action mask empty
  exact Stages.Return.descent X main (D.job_compact B' hb' hg' u) r go reach hl
    (D.frame_exact B' hb' hg' u L' geo) bound.2 hd a f
    (.inl (D.frame_pointwise B' hb' hg' u L' geo pair_mask))

end GI.LogSquared.Wide.Synchronized
end
