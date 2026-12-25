module

public import GIReduce.Vector.Weights.Enumeration.Batch
public import GIReduce.Position.Batches.Mixed.Executed

@[expose] public section

/-!
# Requests made by the ordinary transporter on a weighted cover

The number of recursive calls is independent of the enumeration.
For all other requests use the actual ordered list of batch elements.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector.Enumeration

open GI.Selection BudgetTest Module

variable {G P ι F : Type} {t : ℕ} [Group G] [DecidableEq ι] [Field F]
    {W : Plan ι t} (z : State.{0} G P F W)
    [Finite G] [DecidableEq G] [Fintype P] [DecidableEq P] [DecidableEq F]
    {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)

theorem entry_count (i j : z.p.Index)
    (f : ∀ q, z.N.A.cellReply z.N.η z.p i z.N.D z.N.hc t z.roster.covers z.N.x q) :
    ((z.N.R.entry z.p z.N.D z.N.hc z.roster.covers e z.N.a z.N.b z.N.x z.N.y i j).requests f).length ≤
      2^rowLog W.D W.s t := by
  let R := z.N.R
  have h := z.N.A.cellProgram_count z.N.η z.p i j z.N.D z.N.hc t z.roster.covers z.N.x z.N.y
    (R.corrections z.N.D e z.N.a z.N.b z.N.x) R.recover R.actual (R.listed _)
    e z.N.a z.N.b (R.cyclic _ z.N.D z.N.b z.N.x) (R.cyclic _ z.N.D z.N.b z.N.y)
    (R.elements _) (R.cyclic_spec _ z.N.D z.N.b _).2.2
    (R.cyclic_spec _ z.N.D z.N.b _).2.2 f R.actual_top (R.listed_complete _) (R.listed_length _) R.sizes
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
  exact h.trans (entry z _ (z.p.atRow_mem i))

theorem trace_count (f : Mixed.Service z.p z.N.D z.N.hc z.roster.covers z.N.x) :
    ((z.N.R.certified z.p z.N.D z.N.hc z.roster.covers e z.N.a z.N.b z.N.x z.N.y).requests f).length ≤
      z.p.points.length^2 * 2^rowLog W.D W.s t + 2^(20*z.N.degree+7) := by
  let g := Mixed.extend z.p z.N.D z.N.hc z.roster.covers z.N.x f
  have h := Grid.count (List.finRange z.p.points.length)
    (z.N.R.entry z.p z.N.D z.N.hc z.roster.covers e z.N.a z.N.b z.N.x z.N.y)
    (first g) (fun i j => entry_count z e i j _)
  rw [List.length_finRange] at h
  rw [← List.length_map (f := Subtype.val),Presentation.certified_trace]
  exact link_count g _ _ h (fun _ => Family.outer_count z.N.η z.p _ _ _ _ _)

variable [Finite F] (r : CoverRule.{0} G ι P F t) (ops : Operations.{0} P F)
    (ht : 0 < t) (hd : z.N.degree ≤ 2^t) (hr : r z.N = z.roster)

include hr

theorem children :
    (r.children ops e ht ⟨z.N,hd⟩).length ≤ z.branches := by
  rw [CoverRule.children_eq]
  refine (r.recipe.children_count ops e ht _ (m := z.perEntry) ?_).trans ?_
  · intro B hB
    apply branching z B
    change B ∈ (r z.N).p.points at hB
    rwa [hr] at hB
  · change (r z.N).p.points.length ^ 2 * z.perEntry ≤ z.branches
    rw [hr]
    exact le_rfl

theorem work :
    r.work ops e ht ⟨z.N,hd⟩ ≤ 2^frameLog W.D W.s t := by
  have hc (C : z.N.Cover) (he : C = z.roster)
      (f : Mixed.Service C.p z.N.D z.N.hc C.covers z.N.x) :
      ((z.N.R.certified C.p z.N.D z.N.hc C.covers e z.N.a z.N.b z.N.x z.N.y).requests f).length ≤
        z.p.points.length^2 * 2^rowLog W.D W.s t + 2^(20*z.N.degree+7) := by
    subst C
    exact trace_count z e f
  rw [CoverRule.work_eq]
  exact work_estimate (l := test W.s + extra W.s) z.size z.all_subsets
    (hc _ hr (z.N.dispatch _ _ (r.recipe.next ops e ht ⟨z.N,hd⟩)))
    (z.N.finishing_count ops ht hd _)

end GI.Position.Batches.Mixed.Vector.Enumeration
