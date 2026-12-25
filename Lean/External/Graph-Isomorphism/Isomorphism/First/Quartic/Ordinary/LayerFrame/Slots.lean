module

public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Owner
public import GIReduce.Bound.Height.Pair.Slots
public import GIMachine.First.Quartic.LabelScheme.Roster
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-!
# Numbering the occupied coordinates of the doubled frame

Slots that own no points disappear from the paired frame. Scan the
key to recognize occupied slots and count the occupied indices below
each label. This is its rank in the increasing order used by the frame.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Visible

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Faithful.Ordinary
open GI.RAM.First.Quartic.LabelScheme (bit_exists bit_eq_num)

section

variable {d : ℕ} {j : Internal d} (F : Frame j)

def rank (t : ℕ) := ∑ a : Fin F.m, if a.val < t then bit (a ∈ F.occupied) else 0

theorem rank_count (t : ℕ) : rank F t = (F.occupied.filter fun a => a.val < t).card := by
  have eq (a : Fin F.m) : bit (a ∈ F.occupied) = if a ∈ F.occupied then 1 else 0 := by
    split
    · exact bit_true ‹_›
    · exact bit_false ‹_›
  simp only [rank,eq,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_comm]

theorem rank_exact (a : F.occupied) :
    rank F a.val.val = ((F.occupied.orderIsoOfFin rfl).symm a).val := by
  let e := F.occupied.orderIsoOfFin rfl
  rw [rank_count]
  change _ = (e.symm a).val
  rw [← Fin.card_Iio (e.symm a)]
  symm
  apply Finset.card_bij (fun i _ => (e i).val)
  · intro i hi
    have h : e i < a := by
      have h := e.strictMono (Finset.mem_Iio.mp hi)
      rw [e.apply_symm_apply] at h
      exact h
    exact Finset.mem_filter.mpr ⟨(e i).property,h⟩
  · intro i _ k _ he
    exact e.injective (Subtype.ext he)
  · intro z hz
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hz
    let u : F.occupied := ⟨z,hm⟩
    have hu : u < a := hl
    exact ⟨e.symm u,Finset.mem_Iio.mpr (e.symm.strictMono hu),
      congrArg Subtype.val (e.apply_symm_apply u)⟩

theorem rank_left (x : Fin j.degree) :
    (F.pairedOwner (Fin.castAdd j.degree x)).val = rank F (F.owner x).val := by
  have h := F.paired_owner (.inl x)
  rw [finSumFinEquiv_apply_left] at h
  rw [h]
  exact (rank_exact F (F.position x)).symm

theorem rank_right (x : Fin j.degree) :
    (F.pairedOwner (Fin.natAdd j.degree x)).val =
      F.occupied.card + rank F (F.owner x).val := by
  have h := F.paired_owner (.inr x)
  rw [finSumFinEquiv_apply_right] at h
  rw [h]
  exact congrArg (F.occupied.card + ·) (rank_exact F (F.position x)).symm

end

variable {α : Type} {Γ : Context α} {d : α → ℕ} {j : ∀ i, Internal (d i)}
    {F : ∀ i, Frame (j i)} (hn : Num Γ (fun i => (j i).degree))
    (hk : Word Γ (fun i => FrameTable.Promotion.key (F i).owner))

include hn hk

theorem occupied (a : ∀ i, Fin (F i).m) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => bit (a i ∈ (F i).occupied)) := by
  let n := fun i => (j i).degree
  have h := owner (Γ := Γ.bindFin n) (n := fun z => n z.1) (m := fun z => (F z.1).m)
    (o := fun z => (F z.1).owner) (hk.liftFin n) Sigma.snd (Num.finIndex Γ n)
  apply (bit_exists (q := fun i x => ((F i).owner x).val = (a i).val) hn
    (bit_eq_num h (ha.liftFin n))).congr
  intro i
  simp only [Fin.val_inj,(F i).occupied_iff]

theorem rank_num {t : α → ℕ} (ht : Num Γ t) : Num Γ (fun i => rank (F i) (t i)) := by
  let m := fun i => (F i).m
  have j' := Num.finIndex Γ m
  have hb := occupied (Γ := Γ.bindFin m) (d := fun z => d z.1) (j := fun z => j z.1)
    (F := fun z => F z.1) (hn.liftFin m) (hk.liftFin m) Sigma.snd j'
  exact Num.sumFin (slots hk)
    (f := fun i a => if a.val < t i then bit (a ∈ (F i).occupied) else 0)
    (j'.iteLt (ht.liftFin m) hb (Num.const _ 0))

theorem occupied_count : Num Γ (fun i => (F i).occupied.card) := by
  apply (rank_num (F := F) hn hk (slots hk)).congr
  intro i
  rw [rank_count,Finset.filter_true_of_mem (fun a _ => a.isLt)]

theorem pairedKey : Word Γ (fun i => FrameTable.Promotion.key (F i).pairedOwner) := by
  let n := fun i => (j i).degree
  let m := fun i => n i + n i
  let k := fun i => FrameTable.Promotion.key (F i).owner
  have h := occupied_count (F := F) hn hk
  apply writeKey (hn.add hn) (h.add h)
  have hi := Num.finIndex Γ m
  have hn' := hn.liftFin m
  have hk' := hk.liftFin m
  have hl := rank_num (Γ := Γ.bindFin m) (d := fun z => d z.1) (j := fun z => j z.1)
    (F := fun z => F z.1) hn' hk' (hk'.field (hi.add (Num.const _ 2)))
  have hr := rank_num (Γ := Γ.bindFin m) (d := fun z => d z.1) (j := fun z => j z.1)
    (F := fun z => F z.1) hn' hk' (hk'.field ((hi.sub hn').add (Num.const _ 2)))
  apply (hi.iteLt hn' hl ((h.liftFin m).add hr)).congr
  rintro ⟨i,u⟩
  have he (y : Fin (j i).degree) : field (k i) (y.val+2) = ((F i).owner y).val := by
    rw [show k i = _ from key_eq (F i).owner, field_succ, field_vector]
  obtain ⟨x,rfl⟩ := (finSumFinEquiv (m := (j i).degree) (n := (j i).degree)).surjective u
  cases x with
  | inl x =>
    simp only [finSumFinEquiv_apply_left,Fin.val_castAdd,rank_left]
    change (if x.val < (j i).degree then rank (F i) (field (k i) (x.val + 2))
      else (F i).occupied.card + rank (F i) (field (k i) (x.val - (j i).degree + 2))) = _
    exact Eq.trans (ite_eq_left x.isLt) (congrArg (rank (F i)) (he x))
  | inr x =>
    simp only [finSumFinEquiv_apply_right,Fin.val_natAdd,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right (j i).degree x.val)),Nat.add_sub_cancel_left,rank_right]
    exact congrArg ((F i).occupied.card + ·) (congrArg (rank (F i)) (he x))

end GI.Quartic.OrdinaryRAM.Regular.Layers.Visible
