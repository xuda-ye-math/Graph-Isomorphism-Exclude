module

public import GITheory.Auxiliary.Radical.Kernel

@[expose] public section

/-!
# Pure translations on the unreduced layer

A matched pair of identity residues acts trivially on the linear
part modulo the next power. Its defect agrees with the difference
of its two entries. The units themselves will be computed upstairs.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

variable (g h : L.motions)

theorem image_inv_B : ((L.image g)⁻¹).val = bar F ((L.B g)⁻¹).val := by
  simpa only [map_inv] using L.image_B g⁻¹

theorem raw_trivial (hi : L.image g = 1) (x : L.U) : L.raw g x - x ∈ L.lowerSpace := by
  have hp : (L.P g).val - 1 ∈ Ring.jacobson M := by
    rw [← bar_eq (F := F),← L.image_P,hi,map_one,Units.val_one]
  have hb : ((L.B g)⁻¹).val - 1 ∈ Ring.jacobson M := by
    rw [← bar_eq (F := F),← L.image_inv_B,hi,map_one,inv_one,Units.val_one]
  have ht := L.K.add_mem (L.left hb (L.I.mul_mem_right (L.P g).val x.property))
    (L.right x.property hp)
  rw [sub_mul,one_mul,mul_sub,mul_one,sub_add_sub_cancel,← mul_assoc] at ht
  exact ht

theorem defect_trivial (hi : L.image g = 1) (k : L.internal g) :
    L.defect g - L.diff (L.coeff g k) ∈ L.lowerSpace := by
  have hb : ((L.B g)⁻¹).val - 1 ∈ Ring.jacobson M := by
    rw [← bar_eq (F := F),← L.image_inv_B,hi,map_one,inv_one,Units.val_one]
  have ht := L.left hb (L.before_eq.mp (L.agree g))
  rw [sub_mul,one_mul,mul_sub,Units.inv_mul] at ht
  exact ht

theorem trivial_act (hi : L.image g = 1) (x : L.V) : L.act g x = x := by
  obtain ⟨v,rfl⟩ := L.repr x
  rw [act_cls,L.cls_eq]
  exact L.lower_le (L.raw_trivial _ hi _)

structure Translation (t : L.matched) where
  move : L.motions
  kernel : L.internal move
  image : L.image move = 1
  entries : (L.P move).val = 1 + t.val.1 ∧ (L.B move).val = 1 + t.val.2

namespace Translation

variable {L} {t : L.matched} (z : L.Translation t)

theorem diff : L.diff (L.coeff z.move z.kernel) = L.diff t := by
  apply Subtype.ext
  change (L.P z.move).val - (L.B z.move).val = t.val.1 - t.val.2
  rw [z.entries.1,z.entries.2,add_sub_add_left_eq_sub]

theorem exact : L.defect z.move - L.diff t ∈ L.lowerSpace := by
  rw [← z.diff]
  exact L.defect_trivial _ z.image _

theorem add (g : L.motions) :
    L.defect (g*z.move) - (L.defect g + L.diff t) ∈ L.lowerSpace := by
  rw [L.defect_mul,add_sub_add_comm]
  exact L.lowerSpace.add_mem (L.raw_trivial _ z.image _) z.exact

end Translation

end Layer

end GI.Auxiliary.Radical
