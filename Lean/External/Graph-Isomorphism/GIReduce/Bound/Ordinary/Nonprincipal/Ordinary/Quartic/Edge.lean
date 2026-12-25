module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Growth

@[expose] public section

/-!
# The return from a preliminary chart to a numbered ordinary child

The cheap case keeps the original rows. The heavy case removes exactly
the selected factors and charges a single copy of each quotient. Both
cases retain the entire permutation domain, including the top points.
-/

namespace GI.Abelian.Preliminary.Cover.Chart.Cut

open GI.Service GI.Faithful Subgroup

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} {N : List H} (h : C.Cut q π e N)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G) (z : Test H)

open GI.Height GI.Faithful.Ordinary.Frame

variable [Fintype I] [DecidableEq I] (L : C.Layout)
    (data : h.Geometry L)
    [∀ i, Finite (K i)] {w A : ℕ} (hw : L.Bounded w t) (hs : N = C.relations)
    (moves : Moves π e) (equiv : ∀ i j, Nonempty (K i ≃* K j))
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    {v : I → ℕ} (adm : ∀ i, Admissible (K i) (v i)) (pos : 1 ≤ total v)

include hw hs moves equiv models est adm pos

theorem account :
    let F := h.frame B hb hg z L data
    F.taskMass ≤ GI.CFSG.Scale.ledger * total v ∧
      Mixed.Edge d A (state K v Q w n t) (Mixed.ordinary F) := by
  let F := h.frame B hb hg z L data
  have hn := F.potential_nonneg
  have ht := h.frame_order B hb hg z L data
  rcases h.toValid.run_charged moves equiv models adm with
    ⟨hsmall,cheap,_⟩ | ⟨hlarge,E,hE,ha,price,_⟩
  · have he : listGroup N = q.ker := by
      rw [hs,relations,ite_eq_right (fun h => Bool.false_ne_true (hsmall.symm.trans h)),
        h.denominator]
    let φ := h.plain B hb he
    have hm := (h.mass_eq B hb hg z L data φ).le.trans cheap
    exact ⟨hm,Mixed.Edge.expansion
      (conversion K rfl hn (h.potential_le B hb hg z L data φ)) (by intro hh; cases hh)
      (h.log_le B hb hg z L data φ) ht (h.growth B hb hg z L data hw hm)⟩
  have he : listGroup N = (product π e E).comap q := by
    rw [hs,relations,ite_eq_left hlarge]
    exact h.toValid.residual_eq ha
  let φ := h.quotient B hb he
  have hm := (h.mass_eq B hb hg z L data φ).le.trans price.single
  have hsec : ∀ i, Nontrivial (K i ⧸ E i) → ∃ j, IsSection (K j ⧸ E j) (K i ⧸ E i) :=
    fun i _ => ⟨i,IsSection.of_surjective (MonoidHom.id _) Function.surjective_id⟩
  have hp := h.potential_le B hb hg z L data φ
  have hl := (h.log_le B hb hg z L data φ).trans
    (localBits_le (fun i => K i ⧸ E i) hsec)
  exact ⟨hm,Mixed.Edge.expansion
    (price.step models est pos (fun i => K i ⧸ E i) hsec hn hp)
    (by intro hh; cases hh) hl ht (h.growth B hb hg z L data hw hm)⟩

end GI.Abelian.Preliminary.Cover.Chart.Cut
