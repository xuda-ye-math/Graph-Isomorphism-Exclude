module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Letters
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Axes
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Translating between global and local letter numbers

An active position and a local index determine a unique mark. Both
coordinates are read from the ordered columns, and the inverse scan
therefore returns the exact mark number used by the frame.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

section

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

set_option maxHeartbeats 800000 in
theorem index_iff (k : Fin (F.markCount b)) (p : F.Mark b) :
    ((F.positionNumber b ((F.markNumber b).symm k).1).val = (F.positionNumber b p.1).val ∧
      ((F.markNumber b).symm k).2.val = p.2.val) ↔ k = F.markNumber b p := by
  obtain ⟨⟨a,t⟩,rfl⟩ := (F.markNumber b).surjective k
  obtain ⟨z,u⟩ := p
  rw [Equiv.symm_apply_apply,Fin.val_inj,(F.positionNumber b).injective.eq_iff,
    (F.markNumber b).injective.eq_iff]
  constructor
  · rintro ⟨ha,he⟩
    change a = z at ha
    subst z
    exact congrArg (Sigma.mk a) (Fin.ext he)
  · rintro he
    exact ⟨congrArg Sigma.fst he,congrArg (fun v : F.Mark b => v.2.val) he⟩

end

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ}
    {j : ∀ i, Internal (d i)} {F : ∀ i, Frame (j i)} {b : Bool}

theorem Axes.indices (h : Axes Γ F b) (p : ∀ i, (F i).Active b)
    (hk : Num Γ (fun i => ((F i).positionNumber b (p i)).val)) :
    Num Γ (fun i => (p i).val.1.val) ∧ Num Γ (fun i => (p i).val.2.val) := by
  let k := fun i => (F i).positionNumber b (p i)
  exact ⟨(h.slot k hk).congr (fun i => congrArg (fun t : (F i).Active b => t.val.1.val)
      (((F i).positionNumber b).symm_apply_apply (p i))),
    (h.part k hk).congr (fun i => congrArg (fun t : (F i).Active b => t.val.2.val)
      (((F i).positionNumber b).symm_apply_apply (p i)))⟩

namespace Sizes

theorem liftFin (h : Sizes Γ F b) (n : α → ℕ) :
    Sizes (Γ.bindFin n) (fun z => F z.1) b := by
  refine ⟨h.count.liftFin n,?_⟩
  let m := fun i => (F i).positionCount b
  let Δ := (Γ.bindFin n).bindFin (fun z => m z.1)
  let e : (Σ z : Σ i, Fin (n i), Fin (m z.1)) → (Σ i, Fin (m i)) := fun z => ⟨z.1.1,z.2⟩
  let r : (Γ.bindFin m).Key → Δ.Key := Option.map some
  have hr : ∀ i z, Δ.val (r i) z = (Γ.bindFin m).val i (e z) := by
    rintro (_ | i) z <;> rfl
  exact h.localSize.pull (Δ := Δ) e r hr

theorem index (h : Sizes Γ F b) (p : ∀ i, (F i).Mark b)
    (hk : Num Γ (fun i => ((F i).positionNumber b (p i).1).val))
    (hu : Num Γ (fun i => (p i).2.val)) :
    Num Γ (fun i => ((F i).markNumber b (p i)).val) := by
  let n := fun i => (F i).markCount b
  have h' := h.liftFin n
  have left := h'.parent Sigma.snd (Num.finIndex Γ n)
  have right := h'.letter Sigma.snd (Num.finIndex Γ n)
  apply locate h.markCount (fun i => (F i).markNumber b (p i))
  exact (bit_and (bit_eq_num left (hk.liftFin n)) (bit_eq_num right (hu.liftFin n))).congr
    (fun z => congrArg bit (propext (index_iff (F z.1) b z.2 (p z.1))))

end Sizes
end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
