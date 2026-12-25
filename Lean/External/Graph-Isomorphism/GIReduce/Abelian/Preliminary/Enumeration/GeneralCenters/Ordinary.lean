module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Local
public import GIReduce.Abelian.Preliminary.Quartic.GeneralCenters.Accounting
public import GIReduce.Abelian.Preliminary.Enumeration.GeneralCenters.Dispatch
public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Geometry
public import GIReduce.Abelian.Preliminary.Quartic.Centers.Selected

@[expose] public section

/-!
# The ordinary residual visit over the common top

The cover has two blocks of points and one copy of each row on
each block. Its relations use both copies of the original residual
list. The proof does not require the left coset to cover any row.
-/

namespace GI.Abelian.Preliminary.GeneralCenters

noncomputable section

open GI.Service GI.Faithful GI.Tasks GI.Height GI.Faithful.Ordinary.Frame Subgroup

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Cover.Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)
    (y : Test (H × H)) (L : C.Layout) (data : h.plain_cut.Geometry L)
    [∀ i, Finite (K i)] {w : ℕ} (hw : L.Bounded w t)
    (moves : Moves π e) (equiv : ∀ i j, Nonempty (K i ≃* K j))
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    {v : I → ℕ} (adm : ∀ i, Admissible (K i) (v i)) (pos : 1 ≤ total v)

universe i

variable {k : ℕ} {j : Internal d} {R : Ordinary.Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    (go : Mixed.Respond R T k X node)
    (budget : Mixed.Budget T k) (hd : 5 ≤ d)
    (reach : Mixed.Reached R k (state K v Q w n t))
    (hl : (Mixed.family R k X).label node = (state K v Q w n t).label)
    (hs : C.selected = true) {gate : Prop}

def enumerationOrdinary :
    Branch.Fragment go (Tables.Answer (H × H)) (fun a => gate → y.Correct a)
      (Ready q π.ker C.residual y) (GI.CFSG.Scale.ledger * total v) 0
      (Enumeration.work T j / 3) (Enumeration.calls T j / 3) := by
  let E := h.selectedRows
  letI := h.selectedRows_characteristic hs equiv
  have ha := h.selectedRows_accepted hs equiv
  letI := moves.accepted ha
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
  have bound := account E ha models adm D he B' hb' hg' u L' geo width est pos
    (A := Mixed.factor d k)
  refine enumerationRestore q π.ker C C.roots hW C.residual y go hd ?_
  exact D.dispatch B' hb' hg' u L' geo go models est budget hd reach hl bound.1 bound.2
    (fun r _ => packed_full q π.ker C C.roots hW C.residual y r)

end

end GI.Abelian.Preliminary.GeneralCenters
