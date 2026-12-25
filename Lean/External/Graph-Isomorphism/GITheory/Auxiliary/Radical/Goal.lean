module

public import GITheory.Auxiliary.Radical.Correct

@[expose] public section

/-!
# Comparing the next congruence with the shifted affine equation
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

structure Target where
  u : Mˣ
  normalized : L.before u.val = 1

namespace Target

variable {L} (t : L.Target) (g : L.motions)

def value : L.U :=
  ⟨t.u.val-1,L.before_eq.mp (t.normalized.trans (map_one L.before).symm)⟩

def next := L.after (L.P g).val = L.after (L.B g*t.u).val

theorem error_iff : t.next g ↔ L.after (L.errorUnit g).val = L.after t.u.val := by
  let j := Units.map L.after.toMonoidHom
  change (j (L.P g)).val = (j (L.B g*t.u)).val ↔
    (j ((L.B g)⁻¹*L.P g)).val = (j t.u).val
  rw [← Units.ext_iff,← Units.ext_iff,map_mul,map_mul,map_inv,inv_mul_eq_iff_eq_mul]

theorem next_iff : t.next g ↔ L.defect g - t.value ∈ L.lowerSpace := by
  rw [t.error_iff,L.after_eq]
  change _ ↔ ((L.errorUnit g).val-1) - (t.u.val-1) ∈ L.K
  rw [sub_sub_sub_cancel_right]

def accepts := L.offset g = L.cls t.value

theorem necessary (h : t.next g) : t.accepts g :=
  (L.cls_eq _ _).mpr (L.lower_le ((t.next_iff g).mp h))

def moved (w : L.V) := L.cls t.value - w

theorem shifted_iff (w : L.V) :
    L.act g (-w) + L.shifted g w = t.moved w ↔ t.accepts g := by
  rw [shifted,moved,map_neg,← add_sub_assoc,neg_add_cancel_left,sub_left_inj]
  rfl

def push : L.Target where
  u := (L.B g)⁻¹ * t.u * L.P g
  normalized := by
    rw [Units.val_mul,Units.val_mul,map_mul,map_mul,t.normalized,mul_one,
      ← L.agree_inv,← map_mul,Units.inv_mul,map_one]

theorem value_push :
    (t.push g).value = L.raw g t.value + L.defect g := by
  apply Subtype.ext
  change ((L.B g)⁻¹).val*t.u.val*(L.P g).val - 1 =
    ((L.B g)⁻¹).val*(t.u.val - 1)*(L.P g).val + (((L.B g)⁻¹).val*(L.P g).val-1)
  rw [mul_sub,mul_one,sub_mul,sub_add_sub_cancel]

theorem moved_push [Finite M] (h : L.internal g) {w : L.V} (hw : L.linear w = L.delta) :
    (t.push g).moved w = L.act g (t.moved w) := by
  have he := L.internal_zero g h hw
  rw [shifted,sub_eq_zero] at he
  rw [moved,value_push,map_add,moved,map_sub,act_cls]
  change _ + L.offset g - w = _
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_assoc,add_comm (L.offset g),he])

end Target

end Layer

end GI.Auxiliary.Radical
