module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Pairing

@[expose] public section

/-!
# Separate labels for the two halves of the paired chart

The top slot has index zero on either side. A positive slot on
the second side is shifted by the original number of rows.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary GI.Service GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open ChartRAM GI.Height

namespace Pairing

variable (t : Pairing)

private theorem image_index {I J : Type} [BEq I] [LawfulBEq I] [BEq J] [LawfulBEq J]
    (f : I → J) (hf : Function.Injective f) (l : List I) (i : I) :
    (l.map f).idxOf (f i) = l.idxOf i := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = i
    · subst a
      rw [List.map_cons,List.idxOf_cons_self,List.idxOf_cons_self]
    rw [List.map_cons,List.idxOf_cons_ne _ (hf.ne h),List.idxOf_cons_ne _ h,ih]

attribute [local instance 2000] instBEqOfDecidableEq

private theorem rank_index {I : Type} [DecidableEq I] (s : List I) (h : ∀ x, x ∈ s) (a : I) :
    (GI.Faithful.Rows.rank s h a).val = s.dedup.idxOf a := rfl

theorem rows : t.C.rows = t.x.C.rows.map Sum.inl ++ t.x.C.rows.map Sum.inr := rfl

theorem nodup : t.C.rows.Nodup := by
  rw [t.rows]
  apply (t.x.nodup.map Sum.inl_injective).append (t.x.nodup.map Sum.inr_injective)
  intro a ha hb
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,_,e⟩ := List.mem_map.mp hb
  cases e

theorem slots_exact : t.C.slotList.dedup = t.C.slotList := by
  apply List.dedup_eq_self.mpr
  rw [Cover.Chart.slotList,List.nodup_cons]
  exact ⟨by simp,t.nodup.map (Option.some_injective _)⟩

theorem slot_count : t.C.slotCount = t.x.C.rows.length + t.x.C.rows.length + 1 := by
  rw [Cover.Chart.slotCount,t.slots_exact,Cover.Chart.slotList,List.length_cons,List.length_map,
    t.rows,List.length_append,List.length_map,List.length_map]

theorem index (a : Option (t.x.I ⊕ t.x.I)) : (t.C.slotIndex a).val = slot t.C a := by
  unfold Cover.Chart.slotIndex Cover.Chart.slotCount
  rw [rank_index,t.slots_exact,Cover.Chart.slotList]
  cases a with
  | none => exact List.idxOf_cons_self
  | some i =>
    rw [List.idxOf_cons_ne _ (by simp),image_index _ (Option.some_injective _)]
    rfl

abbrev owner := t.C.slotIndex ∘ t.L.owner
abbrev tag (i : Fin t.x.n) := slot t.x.C (t.x.L.owner i)
abbrev shifted (i : Fin t.x.n) :=
  if t.tag i = 0 then 0 else t.x.C.rows.length + t.tag i

theorem owner_left (i : Fin t.x.n) :
    (t.owner (Fin.castAdd t.x.n i)).val = t.tag i := by
  change (t.C.slotIndex (GeneralPair.owner t.x.C t.x.L (Fin.castAdd _ i))).val = _
  rw [← finSumFinEquiv_apply_left,GeneralPair.owner_left,t.index,tag]
  cases t.x.L.owner i with
  | none => rfl
  | some j =>
    change t.C.rows.idxOf (Sum.inl j) + 1 = t.x.C.rows.idxOf j + 1
    have h : Sum.inl (β := t.x.I) j ∈ t.x.C.rows.map Sum.inl :=
      List.mem_map.mpr ⟨j,t.x.C.complete j,rfl⟩
    rw [t.rows,List.idxOf_append_of_mem h,image_index _ Sum.inl_injective]

theorem owner_right (i : Fin t.x.n) :
    (t.owner (Fin.natAdd t.x.n i)).val = t.shifted i := by
  change (t.C.slotIndex (GeneralPair.owner t.x.C t.x.L (Fin.natAdd _ i))).val = _
  rw [← finSumFinEquiv_apply_right,GeneralPair.owner_right,t.index,shifted,tag]
  cases t.x.L.owner i with
  | none => rfl
  | some j =>
    change t.C.rows.idxOf (Sum.inr j) + 1 =
      if t.x.C.rows.idxOf j + 1 = 0 then 0 else t.x.C.rows.length + (t.x.C.rows.idxOf j + 1)
    have h : Sum.inr (α := t.x.I) j ∉ t.x.C.rows.map Sum.inl := by simp
    rw [t.rows,List.idxOf_append_of_notMem h,List.length_map,image_index _ Sum.inr_injective,
      ite_eq_right (Nat.succ_ne_zero _),Nat.add_assoc]

theorem owners : List.ofFn (fun a => (t.owner a).val) =
    List.ofFn t.tag ++ List.ofFn t.shifted := by
  rw [List.ofFn_add]
  exact congrArg₂ (· ++ ·) (congrArg List.ofFn (funext t.owner_left))
    (congrArg List.ofFn (funext t.owner_right))

theorem key : FrameTable.Promotion.key t.owner =
    Codec.nat.put t.C.slotCount ++ (Codec.nat.put (t.x.n + t.x.n) ++
      ((List.ofFn t.tag).flatMap Codec.nat.put ++ (List.ofFn t.shifted).flatMap Codec.nat.put)) := by
  rw [Layers.Visible.key_eq]
  change Codec.nat.put t.C.slotCount ++ Codec.nat.list.put
    (List.ofFn (fun a => (t.owner a).val)) = _
  simp only [Codec.list,List.length_ofFn]
  rw [t.owners,List.flatMap_append]

namespace Input

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {α β : Type} {Γ : Formula.Context α} {t : α → Pairing} (h : Input Γ t)

include h

theorem slots : Num Γ (fun i => (t i).C.slotCount) :=
  ((h.chart.data.rowCount.add h.chart.data.rowCount).add (Num.const Γ 1)).congr
    (fun i => (t i).slot_count.symm)

theorem shifted : Word Γ (fun i => Codec.nat.list.put (List.ofFn (t i).shifted)) := by
  let n := fun i => (t i).x.n
  let j := Num.finIndex Γ n
  have hi : Num (Γ.bindFin n) (fun z => (t z.1).tag z.2) :=
    ((h.chart.data.owners.liftFin n).field (j.add (Num.const _ 1))).congr
      (fun z => field_vector (t z.1).tag z.2)
  exact Word.vector h.chart.data.degree (f := fun i => (t i).shifted)
    (hi.iteEq (Num.const _ 0) (Num.const _ 0) ((h.chart.data.rowCount.liftFin n).add hi))

theorem key : Word Γ (fun i => FrameTable.Promotion.key (t i).owner) := by
  have left : Word Γ (fun i => (List.ofFn (t i).tag).flatMap Codec.nat.put) :=
    (Labels.readNat (n := fun i => (List.ofFn (t i).tag).length) h.chart.data.owners).2
  have right : Word Γ (fun i => (List.ofFn (t i).shifted).flatMap Codec.nat.put) :=
    (Labels.readNat (n := fun i => (List.ofFn (t i).shifted).length) h.shifted).2
  exact (h.slots.put.append (h.degree.put.append (left.append right))).congr
    (fun i => (t i).key.symm)

end Input

end Pairing

end GI.Quartic.Large.Linear.Jobs.AttachRAM
