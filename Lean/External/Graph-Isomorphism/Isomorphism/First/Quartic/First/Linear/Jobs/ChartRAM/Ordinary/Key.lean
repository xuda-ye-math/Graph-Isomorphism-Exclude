module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Callback.Dispatch
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Ports
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Charts

@[expose] public section

/-!
# Reusing the chart owner column

The frame has a dummy slot at zero followed by the stored row order.
The concrete charts have no repeated rows, so removing duplicate
slots in the mathematical frame does not change an address.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Setting

private theorem some_index {I : Type} [DecidableEq I] (s : List I) (i : I) :
    (s.map some).idxOf (some i) = s.idxOf i := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases h : a = i
    · subst a
      rw [List.map_cons,List.idxOf_cons_self,List.idxOf_cons_self]
    rw [List.map_cons,List.idxOf_cons_ne _ (mt Option.some.inj h),
      List.idxOf_cons_ne _ h,ih]

private theorem rank_index {I : Type} [DecidableEq I] (s : List I) (h : ∀ x, x ∈ s) (a : I) :
    (GI.Faithful.Rows.rank s h a).val = s.dedup.idxOf a := rfl

variable (x : Setting)

theorem slots_exact : x.C.slotList.dedup = x.C.slotList := by
  apply List.dedup_eq_self.mpr
  rw [Cover.Chart.slotList,List.nodup_cons]
  exact ⟨by simp,x.nodup.map (Option.some_injective _)⟩

theorem slot_count : x.C.slotCount = x.C.rows.length + 1 := by
  rw [Cover.Chart.slotCount,x.slots_exact,Cover.Chart.slotList,List.length_cons,List.length_map]

private theorem lawful {I : Type} (a b : BEq I) [ha : @LawfulBEq I a]
    [hb : @LawfulBEq I b] : a = b := by
  have h : @BEq.beq I a = @BEq.beq I b := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    rw [@beq_iff_eq I a ha,@beq_iff_eq I b hb]
  cases a
  cases b
  congr

theorem slot_index (a : Option x.I) : (x.C.slotIndex a).val = slot x.C a := by
  unfold Cover.Chart.slotIndex Cover.Chart.slotCount
  rw [rank_index]
  rw [x.slots_exact,Cover.Chart.slotList]
  rw [lawful (instBEqOfDecidableEq : BEq (Option x.I)) inferInstance]
  cases a with
  | none => exact List.idxOf_cons_self
  | some i =>
    rw [List.idxOf_cons_ne _ (by simp),some_index]
    rfl

abbrev owner := x.C.slotIndex ∘ x.L.owner

theorem key :
    FrameTable.Promotion.key x.owner = Codec.nat.put x.C.slotCount ++ Codec.nat.list.put x.X.owners := by
  rw [Visible.key_eq]
  simp only [owner,Function.comp_apply,x.slot_index]
  rfl

end Setting

namespace Given

variable {α β : Type} {Γ : Context α} {x : α → Setting} (h : Given Γ x)
include h

theorem slots : Num Γ (fun i => (x i).C.slotCount) :=
  (h.data.rowCount.add (Num.const Γ 1)).congr (fun i => (x i).slot_count.symm)

theorem key : Word Γ (fun i => FrameTable.Promotion.key (x i).owner) :=
  (h.slots.put.append h.data.owners).congr (fun i => (x i).key.symm)

end Given
end GI.Quartic.Large.Linear.Jobs.ChartRAM


