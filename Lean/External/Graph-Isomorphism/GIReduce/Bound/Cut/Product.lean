module

public import GIReduce.Bound.Cut.Focus

@[expose] public section

/-!
# The full direct product and its conjugation action

The inverse to projection reads each point's image from its own
factor. No factorization routine or choice of lifts is needed for
computing the inverse.
-/

namespace GI.Faithful.Terminal

open GI.Bound

variable {d : ℕ} {x : Input d} {p : Monomial} (t : Terminal x p)

abbrev Part (a : Fin t.m) := (t.focus a).range
abbrev Parts := (a : Fin t.m) → t.Part a

theorem part_le (a : Fin t.m) : t.Part a ≤ t.Base := by
  unfold Part
  rw [t.focus_range]
  rintro _ ⟨u,rfl⟩
  exact t.topMap_join _

theorem part_outside (a : Fin t.m) (z : t.Part a) (i : Fin x.degree) (hi : t.cell i ≠ a) :
    z.val.val i = i := by
  obtain ⟨z,⟨k,rfl⟩⟩ := z
  rw [t.focus_apply,ite_eq_right hi]

theorem part_fixed (a : Fin t.m) (z : t.Part a) (i : Fin x.degree) :
    t.cell (z.val.val i) = t.cell i :=
  t.base_fixed ⟨z.val,t.part_le a z.property⟩ i

def coordinates : t.Base →* t.Parts :=
  MonoidHom.pi fun a => (t.focus a).rangeRestrict

def read (z : t.Parts) (i : Fin x.degree) := (z (t.cell i)).val.val i

theorem read_fixed (z : t.Parts) (i : Fin x.degree) :
    t.cell (t.read z i) = t.cell i := t.part_fixed _ _ _

theorem read_mul (z w : t.Parts) (i : Fin x.degree) :
    t.read (z*w) i = t.read z (t.read w i) := by
  change _ = (z (t.cell (t.read w i))).val.val _
  rw [t.read_fixed]
  rfl

def assembly (z : t.Parts) : Equiv.Perm (Fin x.degree) where
  toFun := t.read z
  invFun := t.read z⁻¹
  left_inv i := by rw [← t.read_mul,inv_mul_cancel]; rfl
  right_inv i := by rw [← t.read_mul,mul_inv_cancel]; rfl

theorem part_source (z : t.Parts) (a : Fin t.m) :
    ∃ u : t.K, t.single a u = (z a).val := by
  exact (show t.Part a ≤ (t.single a).range from (t.focus_range a).le) (z a).property

theorem assembly_mem (z : t.Parts) : t.assembly z ∈ t.extended := by
  choose f hf using t.part_source z
  have he : t.assembly z = t.patch f := by
    apply Equiv.ext
    intro i
    change (z (t.cell i)).val.val i = _
    rw [← hf,t.single_apply,t.patch_apply,ite_eq_left rfl]
  rw [he]
  exact (t.join f).property

def assemble (z : t.Parts) : t.Base :=
  ⟨⟨t.assembly z,t.assembly_mem z⟩,by
    rw [MonoidHom.mem_ker]
    apply Equiv.ext
    intro a
    obtain ⟨i,rfl⟩ := t.onto a
    rw [t.topMap_apply]
    exact t.read_fixed z i⟩

theorem assemble_coordinates (k : t.Base) : t.assemble (t.coordinates k) = k := by
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro i
  change (t.focus (t.cell i) k).val i = _
  rw [t.focus_apply,ite_eq_left rfl]

theorem coordinates_assemble (z : t.Parts) : t.coordinates (t.assemble z) = z := by
  funext a
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro i
  change (t.focus a (t.assemble z)).val i = _
  rw [t.focus_apply]
  change (if t.cell i = a then (z (t.cell i)).val.val i else i) = _
  split
  · rename_i he
    rw [he]
  · exact (t.part_outside a (z a) i ‹_›).symm

def decomposition : t.Base ≃* t.Parts where
  toFun := t.coordinates
  invFun := t.assemble
  left_inv := t.assemble_coordinates
  right_inv := t.coordinates_assemble
  map_mul' := map_mul t.coordinates

theorem conjugate_focus (e : t.extended) (a : Fin t.m) (k : t.Base) :
    t.focus (t.topMap e a) (MulAut.conjNormal e k) = e * t.focus a k * e⁻¹ := by
  apply Subtype.ext
  apply Equiv.ext
  intro j
  obtain ⟨i,rfl⟩ := e.val.surjective j
  rw [t.focus_apply,← t.topMap_apply,MulAut.conjNormal_apply]
  simp only [Equiv.apply_eq_iff_eq,Subgroup.coe_mul,Subgroup.coe_inv,Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def,Equiv.symm_apply_apply,t.focus_apply]
  split <;> rfl

end GI.Faithful.Terminal
