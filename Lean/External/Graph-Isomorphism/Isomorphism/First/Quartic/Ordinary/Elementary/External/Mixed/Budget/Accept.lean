module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Budget.Slots

@[expose] public section

/-!
# The three-part mixed kernel test

For each of the first two masks, scan the anchors of its positions.
For the last mask, scan only the corresponding outer points. These
tests compute membership in the full kernel on arbitrary elements of
the eligible subgroup, not just on the current generator list.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Budget

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.Position GI.Position.BudgetTest

open GI.RAM.QuarticProjection.Listed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Affine.Chart

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

private theorem scan {A : α → Board} (I : ∀ i, Finset (A i).X) (p : ∀ i, (A i).X → Prop)
    (h : Shown Γ A I)
    (test : Num (Γ.bindFin fun i => (A i).n)
      (fun z => bit (p z.1 ((A z.1).slot z.2)))) :
    Num Γ (fun i => bit (∀ x ∈ I i, p i x)) := by
  have bits := bit_not (bit_and (Shown.bits h) (bit_not test))
  apply (bit_forall (Shown.size h) (q := fun i j =>
    ¬(j ∈ (A i).image (I i) ∧ ¬p i ((A i).slot j))) bits).congr
  intro i
  refine congrArg bit (propext ⟨?_,?_⟩)
  · intro u x hx
    let k := (A i).rank x
    have e : (A i).slot k = x := (A i).rank.symm_apply_apply _
    have hk : k ∈ (A i).image (I i) := ((A i).member _ _).mpr (e.symm ▸ hx)
    exact e ▸ not_not.mp (fun hn => u k ⟨hk,hn⟩)
  · exact fun u j hm => hm.2 (u _ (((A i).member _ _).mp hm.1))

private theorem check_iff {A X S : Type} [Group A] [Group S] [DecidableEq A] [DecidableEq X]
    (f : S →* Wreath A X) (r : BudgetTest.Row X) (g : S) :
    BudgetTest.accepts f r g = true ↔
      (∀ x ∈ r.1, (f g).outer x = x ∧ (f g).base x = 1) ∧
      (∀ x ∈ r.2.1, (f g).outer x = x ∧ (f g).base x = 1) ∧
      (∀ x ∈ r.2.2, (f g).outer x = x) := by
  rw [BudgetTest.accepts,decide_eq_true_eq]

theorem check (h : Surface Γ b) (r : ∀ i, (b i).rowType) (g : ∀ i, (b i).eligible)
    (hr : Word Γ (fun i => (b i).rowWord (r i)))
    (hg : Scan.Table Γ (fun i => (b i).perm (g i))) :
    Num Γ (fun i => bit (BudgetTest.accepts (b i).testMap (r i) (g i) = true)) := by
  let m := fun i => (b i).panel.n
  let Γ' := Γ.bindFin m
  let k := fun z : Σ i, Fin (m i) => first (b z.1) z.2
  let l := fun z : Σ i, Fin (m i) => second (b z.1) z.2
  have hk : Num Γ' (fun z => (k z).val) :=
    ((slots h).liftFin m).image (j := Sigma.snd) (Num.finIndex Γ m)
  have hl : Num Γ' (fun z => (l z).val) :=
    address (h.liftFin m) Sigma.snd (Num.finIndex Γ m)
  have fixed := Anchor.equal ((hg.liftFin m).apply (j := k) hk) hk
  have locked := Anchor.equal (((hg.inv h.visible.total).liftFin m).apply (j := l) hl) hl
  let f := fun i => (b i).testMap (g i)
  let a := fun i x => (f i).outer x = x ∧ (f i).base x = 1
  let c := fun i x => (f i).outer x = x
  have ha : Num Γ' (fun z => bit (a z.1 ((b z.1).panel.slot z.2))) :=
    locked.congr fun z => congrArg bit (propext (idle _ _ _))
  have hc : Num Γ' (fun z => bit (c z.1 ((b z.1).panel.slot z.2))) :=
    fixed.congr fun z => congrArg bit (propext (outer _ _ _))
  obtain ⟨p,u,v⟩ := unpack hr
  let A := fun i => (b i).panel
  have f₁ := scan (A := A) (fun i => (r i).1) a p ha
  have f₂ := scan (A := A) (fun i => (r i).2.1) a u ha
  have f₃ := scan (A := A) (fun i => (r i).2.2) c v hc
  exact (bit_and f₁ (bit_and f₂ f₃)).congr fun i =>
    congrArg bit (propext (check_iff (b i).testMap (r i) (g i)).symm)

theorem matching (h : Surface Γ b) (r : ∀ i, (b i).rowType)
    (hr : Word Γ (fun i => (b i).rowWord (r i))) :
    Seed.Matches Γ (fun i => cosets (effective (b i).testMap (r i)))
      (fun _ => QuotientGroup.mk 1) (fun i => (b i).perm) := by
  intro β Δ e k he g z hg hz
  have h' := h.pull e k he
  have hn := h'.visible.total
  have wt : Scan.Table Δ (fun i => (b (e i)).perm (g i * (z i)⁻¹)) :=
    Word.congr (hg.mul (hz.inv hn) hn) fun _ => by dsimp only; erw [map_mul,map_inv]
  exact (check h' (fun i => r (e i)) (fun i => g i * (z i)⁻¹) (hr.pull e k he) wt).congr
    fun i => congrArg bit (propext (cosets_iff (effective (b (e i)).testMap (r (e i)))
      (g i) (z i)).symm)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Budget
