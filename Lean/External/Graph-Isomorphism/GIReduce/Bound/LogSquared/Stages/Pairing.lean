module

public import GIReduce.Bound.LogSquared.Stages.Assemble
public import GIReduce.Abelian.Preliminary.Quartic.Centers.Handler

@[expose] public section

/-!
# A paired ordinary return for the center constraint
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Stages
open GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover GI.Abelian.Preliminary.Cover.Chart
open GI.Bound GI.Faithful.Ordinary GI.Tasks
open GI.Service GI.Faithful Subgroup

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Cut q π e C.relations)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G) (p : GeneratorCoset (H × H))

open GI.Height GI.Faithful.Ordinary.Frame GI.Abelian.Preliminary.Centers

variable (L : C.Layout)
    (data : h.Geometry L)
    [∀ i, Finite (K i)] {w : ℕ} (hw : L.Bounded w t)
    (moves : Moves π e) (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal]
    (ha : ∀ i, GI.Abelian.Heavy.Accept (E i)) (hs : C.selected = true)
    (main : GI.CFSG)
    {v : I → ℕ} (adm : ∀ i, GI.Abelian.Preliminary.Admissible (K i) (v i))

universe i

variable {k : ℕ} {j : Internal d} {R : Ordinary.Frame j} {c : Rules} {l u : ℕ}
    {X : Tariff.Auxiliary.{i}} {node : Track.Ticket R k ⊕ X.Job}
    (go : Track.Respond R k X c l u node)
    (r : Track.Reserve R k c u) (hd : 5 ≤ d)
    (reach : Track.Reaches R k (state K v Q w n t))
    (hl : (Track.family R k X).label node = (state K v Q w n t).label)
    {gate : Prop}

def pairing (a fee : ℕ) :
    Fragment go (Tables.Answer (H × H)) (C.gated q gate (.centers p)) True
      (GI.CFSG.Scale.ledger * total v) 0 (Track.returnCost j k a + fee + fee) 1 := by
  let Z := product π e (Direct.centers E)
  letI : Z.Normal := moves.centers ha
  letI := moves.accepted ha
  let W := C.computed.centers C
  have hW : listGroup W = Z.comap q := h.toValid.computed_correct.centers_eq h.toValid E ha
  have hN := h.toValid.residual_eq ha
  let D := Paired.cut q C π e E h.toValid W hW C.residual hN
  let ht := Paired.same_top q Z C π h.top (product_le _ _ _)
  let L' := Paired.layout q Z C W hW L data.action ht
  have geo : D.Geometry L' :=
    Paired.geometry q C π e E h.toValid W hW C.residual hN L data.action
      data.degree data.linked data.rows
  have width := Paired.width q Z C W hW L data.action ht hw
  let B' := Paired.generators q Z C W hW B
  have hb' := Paired.generated q Z C W hW B hb
  have hg' := classBound Z hg
  let u := test q Z C W hW B p
  have he : listGroup (Paired.relations q Z C W hW C.residual) =
      (product (top π Z) (decomposition π e E) (rowDiag E)).comap (Paired.denote q Z) := by
    rw [product_eq_diag]
    exact Paired.relations_comap q Z C W hW _ C.residual h.denominator hN
  have bound := account E D he B' hb' hg' u L' geo ha main.factors adm
    (Paired.growth K D B' hb' hg' u L' geo width) (A := Track.weight d k)
  let child := Return.descend main (D.job_compact B' hb' hg' u) r go reach hl
    (D.frame_exact B' hb' hg' u L' geo) bound.2 hd a
  let step := child.finish (done := u.Correct)
    (Cut.recover (Paired.relations q Z C W hW C.residual) u) fee
    (fun b hx => D.job_good B' hb' hg' u (diagonal_le q Z C W hW B p h.denominator hb C.residual) _ hx)
  let answer := step.finish (done := C.gated q gate (.centers p))
    (fun x => x.map (GeneratorCoset.project (Paired.read q Z))) fee
    (fun b hx _ hal => decode q Z C W hW B p h.denominator hb b hx
      (by rw [← show C.denotedCenter q = Z from h.toValid.center_eq hs ha]; exact hal))
  exact answer.adapt id bound.1 le_rfl

end GI.LogSquared.Wide.Stages
end
