module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Local
public import GITheory.FPT.Outer
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Edge
public import GIReduce.Abelian.Preliminary.Quartic.Centers.Budget
public import GITheory.Abelian.Preliminary.Double.Product

@[expose] public section

/-!
# Charging both residual copies

The first ordinary test compares two copies of each quotient. The
second pays for a third copy and a single center. Even their combined
mass fits the original preliminary budget.
-/

namespace GI.Abelian.Preliminary.GeneralCenters

open GI.Height GI.Faithful GI.Faithful.Ordinary.Frame Subgroup

variable {I : Type} [Fintype I] {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal]
    {v : I → ℕ} (ha : ∀ i, Heavy.Accept (E i))
    (models : GI.CFSG.Factors) (adm : ∀ i, Admissible (K i) (v i))

theorem two_copies :
    total (fun j : I ⊕ I => mass (K (Double.idx j) ⧸ E (Double.idx j))) =
      2 * total (fun i => mass (K i ⧸ E i)) := by
  rw [total,Fintype.sum_sum_type,two_mul]
  rfl

include ha models adm in
theorem combined :
    total (fun j : I ⊕ I => mass (K (Double.idx j) ⧸ E (Double.idx j))) +
      total (fun i => mass (Centers.row E i ⧸ Centers.rowDiag E i)) ≤ GI.CFSG.Scale.ledger * total v := by
  rw [two_copies,Centers.total_eq]
  apply cap GI.CFSG.Scale.outer_window
  have h := (large_ledger models.outer_order adm ha).1
  rw [mul_assoc]
  omega

variable {d n t : ℕ} {H : Subgroup (Perm (n+n))} {Q : Subgroup (Perm t)}
    {Y : Type} [Group Y] [DecidableEq I] {C : Cover.Chart H Q (I ⊕ I) (n+n)}
    {q : H →* Y} {π : Y →* Q} {e : π.ker ≃* (∀ j : I ⊕ I, K (Double.idx j))}
    {N : List H} (h : C.Cut q π e N)
    (he : listGroup N = (product π e (fun j => E (Double.idx j))).comap q)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d Y)
    (u : Test H) (L : C.Layout) (data : h.Geometry L)
    {w A : ℕ} (hw : L.Bounded (2 * max w t) t)

include hw in
theorem growth (hm : (h.frame B hb hg u L data).taskMass ≤ GI.CFSG.Scale.ledger * total v) :
    Mixed.Growth A (state K v Q w n t) (Mixed.ordinary (h.frame B hb hg u L data)) := by
  let x := state K v Q w n t
  let y := Mixed.ordinary (h.frame B hb hg u L data)
  have hd : y.topDomain ≤ x.weight A := x.domain_le A
  have hc : y.cover ≤ GI.CFSG.Scale.massGrowth * x.cover := by
    change n+n ≤ GI.CFSG.Scale.massGrowth*n
    rw [← two_mul]
    exact Nat.mul_le_mul_right _ ((by decide : 2 ≤ 2^49).trans GI.CFSG.Scale.massGrowth_ge)
  refine ⟨hm.trans (Nat.mul_le_mul_right _ GI.CFSG.Scale.ledger_le_growth),
    hd.trans (Nat.le_mul_of_pos_left _ (by decide)),?_,.inl hc⟩
  have hh : y.width ≤ 2 * max w t :=
    (h.width_bound B hb hg u L data hw).trans (max_le le_rfl
      ((le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by decide))))
  rcases le_total t w with he | he
  · rw [max_eq_left he] at hh
    refine .inl ((Nat.mul_le_mul hh hm).trans ?_)
    rw [mul_mul_mul_comm, show 2 * GI.CFSG.Scale.ledger = GI.CFSG.Scale.massGrowth by
      unfold GI.CFSG.Scale.ledger GI.CFSG.Scale.massGrowth
      omega]
    exact Nat.le_refl _
  rw [max_eq_right he] at hh
  exact .inr (hh.trans (Nat.mul_le_mul_left _ (x.domain_le A)))

include he hw ha models adm in
theorem account (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) (pos : 1 ≤ total v) :
    let F := h.frame B hb hg u L data
    F.taskMass ≤ GI.CFSG.Scale.ledger * total v ∧
      Mixed.Edge d A (state K v Q w n t) (Mixed.ordinary F) := by
  let F := h.frame B hb hg u L data
  let φ := h.quotient B hb he
  have hm := (h.mass_eq B hb hg u L data φ).le.trans
    ((Nat.le_add_right _ _).trans (combined E ha models adm))
  have hc : Charges v E :=
    ⟨fun i => (ha i).half,(two_copies E).symm.le.trans
      ((Nat.le_add_right _ _).trans (combined E ha models adm)),
      (large_ledger models.outer_order adm ha).2⟩
  let U := fun j : I ⊕ I => K (Double.idx j) ⧸ E (Double.idx j)
  have hs : ∀ j, Nontrivial (U j) → ∃ i, IsSection (K i ⧸ E i) (U j) :=
    fun j _ => ⟨Double.idx j,IsSection.of_surjective (MonoidHom.id _) Function.surjective_id⟩
  have hp := h.potential_le B hb hg u L data φ
  have hl := (h.log_le B hb hg u L data φ).trans (localBits_le U hs)
  exact ⟨hm,Mixed.Edge.expansion
    (hc.step models est pos U hs F.potential_nonneg hp) (by intro hh; cases hh)
    hl (h.frame_order B hb hg u L data) (growth h B hb hg u L data hw hm)⟩

end GI.Abelian.Preliminary.GeneralCenters
