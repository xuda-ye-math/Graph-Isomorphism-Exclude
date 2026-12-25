module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Outer
public import GIReduce.Abelian.Preliminary.Quartic.Centers.Budget
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Edge
public import GITheory.Bound.Intersection.Wreath

@[expose] public section

/-!
# A decreasing ordinary edge for the diagonal cut

The original chart gives the parent label. Only the selected row groups
and the cut determine the child factors. This separates their estimates
from the numbering of the two copies of the permutation domain.
-/

namespace GI.Abelian.Preliminary.Centers

open GI.Service GI.Faithful GI.Height GI.Faithful.Ordinary.Frame Subgroup

theorem classBound {d : ℕ} {G : Type} [Group G] (Z : Subgroup G) [Z.Normal]
    (hg : GammaHat d G) : GammaHat d (pairs (MonoidHom.id G) Z) :=
  (Wreath.product_class hg hg).subgroup _

variable {I : Type} [Fintype I] {K : I → Type}
    [∀ i, Group (K i)] [∀ i, Finite (K i)]
    (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal]

theorem bits_bound :
    localBits (fun i => row E i ⧸ rowDiag E i) ≤ localBits K := by
  apply Finset.sup_le
  intro i _
  exact (Nat.clog_mono_right _ (card_le (E i))).trans (bits_le K i)

variable {d n t : ℕ} {H : Subgroup (Perm (n+n))} {Q : Subgroup (Perm t)}
    {Y : Type} [Group Y] [DecidableEq I] {C : Cover.Chart H Q I (n+n)}
    {q : H →* Y} {π : Y →* Q} {e : π.ker ≃* (∀ i, row E i)}
    {N : List H} (h : C.Cut q π e N)
    (he : listGroup N = (product π e (rowDiag E)).comap q)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d Y)
    (u : Test H) (L : C.Layout) (data : h.Geometry L)
    {w A : ℕ} {v : I → ℕ} (ha : ∀ i, Heavy.Accept (E i))
    (models : GI.CFSG.Factors) (adm : ∀ i, Admissible (K i) (v i))

include he ha models adm in
theorem account (growth : (h.frame B hb hg u L data).taskMass ≤ GI.CFSG.Scale.ledger * total v →
    Mixed.Growth A (state K v Q w n t) (Mixed.ordinary (h.frame B hb hg u L data))) :
    let F := h.frame B hb hg u L data
    F.taskMass ≤ GI.CFSG.Scale.ledger * total v ∧
      Mixed.Edge d A (state K v Q w n t) (Mixed.ordinary F) := by
  let F := h.frame B hb hg u L data
  let φ := h.quotient B hb he
  have cost := combined E models.outer_order GI.CFSG.Scale.outer_window adm ha
  have hm := (h.mass_eq B hb hg u L data φ).le.trans ((Nat.le_add_left _ _).trans cost)
  have hp := (h.potential_le B hb hg u L data φ).trans (peak_bound E ha)
  have hl := (h.log_le B hb hg u L data φ).trans (bits_bound E)
  exact ⟨hm,Mixed.Edge.expansion
    (conversion K rfl F.potential_nonneg hp) (by intro hh; cases hh)
    hl (h.frame_order B hb hg u L data) (growth hm)⟩

end GI.Abelian.Preliminary.Centers
