module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Parts

@[expose] public section

/-!
# Charging top padding separately from ordinary row width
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
    {w : ℕ} (hw : L.Bounded w t)

include hw

theorem width_bound : (h.frame B hb hg z L data).slotWidth ≤ max w t := by
  let F := h.frame B hb hg z L data
  apply Finset.sup_le
  intro a _
  rw [F.slotSize_card,← Nat.card_eq_fintype_card]
  let f : {y // F.owner y = a} → {y // L.owner y = C.slotIndex.symm a} :=
    fun y => ⟨y.val,C.slotIndex.eq_symm_apply.mpr y.property⟩
  have hf : Function.Injective f := by
    intro a b he
    have ht := congrArg Subtype.val he
    exact Subtype.ext ht
  exact (Nat.card_le_card_of_injective f hf).trans (hw _)

variable [∀ i, Finite (K i)] {v : I → ℕ} {A : ℕ}

theorem growth (hm : (h.frame B hb hg z L data).taskMass ≤ GI.CFSG.Scale.ledger * total v) :
    Mixed.Growth A (state K v Q w n t) (Mixed.ordinary (h.frame B hb hg z L data)) := by
  let x := state K v Q w n t
  let y := Mixed.ordinary (h.frame B hb hg z L data)
  have hm' : y.mass ≤ GI.CFSG.Scale.massGrowth * x.mass :=
    hm.trans (Nat.mul_le_mul_right _ GI.CFSG.Scale.ledger_le_growth)
  have hd : y.topDomain ≤ x.weight A := x.domain_le A
  have hc : y.cover ≤ GI.CFSG.Scale.massGrowth * x.cover := Nat.le_mul_of_pos_left n ((by decide : 0 < 2^49).trans_le GI.CFSG.Scale.massGrowth_ge)
  refine ⟨hm',hd.trans (Nat.le_mul_of_pos_left _ (by decide)),?_,.inl hc⟩
  have hh : y.width ≤ max w t := h.width_bound B hb hg z L data hw
  rcases le_total t w with he | he
  · exact .inl (Mixed.Growth.same_width hm' (hh.trans (max_le le_rfl he)))
  exact .inr ((hh.trans (max_le he le_rfl)).trans
    (hd.trans (Nat.le_mul_of_pos_left _ (by decide))))

end GI.Abelian.Preliminary.Cover.Chart.Cut
