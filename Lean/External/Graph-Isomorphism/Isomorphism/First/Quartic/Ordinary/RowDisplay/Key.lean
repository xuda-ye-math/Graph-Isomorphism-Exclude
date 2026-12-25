module

public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Basic
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Owner
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Compact owner numbering for a restoration frame

Only occupied rows appear as slots. Their positions are their ranks
in the increasing list of occupied rows. A final dummy slot holds the
whole top domain, even when no marks are present.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful
open GI.RAM.First.Quartic.LabelScheme (bit_exists bit_eq_num)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Visible (writeKey key_eq)

variable (p : Panel)

def rank (t : ℕ) := ∑ a : Fin p.k, if a.val < t then bit (a ∈ p.x.active) else 0

theorem rank_count (t : ℕ) : p.rank t = (p.x.active.filter fun a => a.val < t).card := by
  have eq (a : Fin p.k) : bit (a ∈ p.x.active) = if a ∈ p.x.active then 1 else 0 := by
    split
    · exact bit_true ‹_›
    · exact bit_false ‹_›
  simp only [rank,eq,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_comm]

theorem rank_exact (a : p.x.active) :
    p.rank a.val.val = ((p.x.active.orderIsoOfFin rfl).symm a).val := by
  let e := p.x.active.orderIsoOfFin rfl
  rw [rank_count]
  change _ = (e.symm a).val
  rw [← Fin.card_Iio (e.symm a)]
  symm
  apply Finset.card_bij (fun i _ => (e i).val)
  · intro i hi
    have h := e.strictMono (Finset.mem_Iio.mp hi)
    rw [e.apply_symm_apply] at h
    exact Finset.mem_filter.mpr ⟨(e i).property,h⟩
  · intro i _ j _ he
    exact e.injective (Subtype.ext he)
  · intro z hz
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hz
    let u : p.x.active := ⟨z,hm⟩
    have hu : u < a := hl
    exact ⟨e.symm u,Finset.mem_Iio.mpr (e.symm.strictMono hu),
      congrArg Subtype.val (e.apply_symm_apply u)⟩

theorem owner_left (y : Fin p.s) :
    (p.x.owner (Fin.castAdd p.n y)).val = p.x.active.card := by
  rw [← finSumFinEquiv_apply_left,p.x.owner_top]
  change p.x.active.card + 0 = _
  rfl

theorem owner_right (y : Fin p.n) :
    (p.x.owner (Fin.natAdd p.s y)).val = p.rank (p.x.P.owner y).val := by
  rw [← finSumFinEquiv_apply_right,p.x.owner_point]
  exact (p.rank_exact (p.x.position y)).symm

namespace Known

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel} (h : Known Γ p)
include h

theorem active (a : ∀ i, Fin (p i).k) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => bit (a i ∈ (p i).x.active)) := by
  let n := fun i => (p i).n
  have ho := (h.liftFin n).owner Sigma.snd (Num.finIndex Γ n)
  apply (bit_exists (q := fun i y => ((p i).x.P.owner y).val = (a i).val)
    h.marks (bit_eq_num ho (ha.liftFin n))).congr
  intro i
  simp only [Fin.val_inj,(p i).x.active_iff]

theorem rank_num {t : α → ℕ} (ht : Num Γ t) :
    Num Γ (fun i => (p i).rank (t i)) := by
  let k := fun i => (p i).k
  have j := Num.finIndex Γ k
  have hb := (h.liftFin k).active Sigma.snd j
  exact Num.sumFin h.rows
    (f := fun i a => if a.val < t i then bit (a ∈ (p i).x.active) else 0)
    (j.iteLt (ht.liftFin k) hb (Num.const _ 0))

theorem active_count : Num Γ (fun i => (p i).x.active.card) := by
  apply (h.rank_num h.rows).congr
  intro i
  rw [rank_count,Finset.filter_true_of_mem (fun a _ => a.isLt)]

theorem basic_key : Word Γ (fun i => FrameTable.Promotion.key (p i).x.P.owner) :=
  writeKey h.marks h.rows
    ((h.liftFin (fun i => (p i).n)).owner Sigma.snd (Num.finIndex Γ _))

theorem key : Word Γ (fun i => FrameTable.Promotion.key (p i).x.owner) := by
  let n := fun i => (p i).s + (p i).n
  let u := fun i => FrameTable.Promotion.key (p i).x.P.owner
  have count := h.active_count
  apply writeKey (h.topDegree.add h.marks) (count.add (Num.const _ 1))
  have hi := Num.finIndex Γ n
  have hs := h.topDegree.liftFin n
  have hr := (h.liftFin n).rank_num
    ((h.basic_key.liftFin n).field ((hi.sub hs).add (Num.const _ 2)))
  apply (hi.iteLt hs (count.liftFin n) hr).congr
  rintro ⟨i,z⟩
  have he (y : Fin (p i).n) : field (u i) (y.val+2) = ((p i).x.P.owner y).val := by
    rw [show u i = _ from key_eq (p i).x.P.owner,field_succ,field_vector]
  obtain ⟨x,rfl⟩ := (finSumFinEquiv (m := (p i).s) (n := (p i).n)).surjective z
  cases x with
  | inl x =>
    simp only [finSumFinEquiv_apply_left,Fin.val_castAdd,owner_left]
    exact ite_eq_left x.isLt
  | inr x =>
    simp only [finSumFinEquiv_apply_right,Fin.val_natAdd,owner_right,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right (p i).s x.val)),Nat.add_sub_cancel_left]
    exact congrArg (p i).rank (he x)

end Known
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

