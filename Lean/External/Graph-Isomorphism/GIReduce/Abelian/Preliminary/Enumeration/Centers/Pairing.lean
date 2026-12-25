module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Local
public import GIReduce.Abelian.Preliminary.Quartic.Centers.Accounting
public import GIReduce.Abelian.Preliminary.Enumeration.Centers.Dispatch
public import GIReduce.Abelian.Preliminary.Quartic.Paired.Geometry

@[expose] public section

/-!
# One ordinary call for an aligned center equation

The chart and its row layout are doubled. The ambient paired cover,
top roots, diagonal denominator and equality subgroup are all built
from existing lists. Recovery after the call uses the unreduced left
coset, so it requires no saturation invariant of an earlier reply.
-/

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

def enumerationPairing :
    Branch.Fragment go (Tables.Answer (H × H)) (C.gated q gate (.centers p)) True
      (GI.CFSG.Scale.ledger * total v) 0 (Enumeration.work T j / 3) (Enumeration.calls T j / 3) := by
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
  have bound := account E D he B' hb' hg' u L' geo ha models adm
    (Paired.growth K D B' hb' hg' u L' geo width) (A := Mixed.factor d k)
  refine enumerationRestore q Z C W hW B p h.denominator hb go hd (h.toValid.center_eq hs ha) ?_
  exact D.dispatch B' hb' hg' u L' geo go models est price hd reach hl bound.1 bound.2
    (fun _ _ => diagonal_le q Z C W hW B p h.denominator hb C.residual)

end

end GI.Abelian.Preliminary.Centers
