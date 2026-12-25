module

public import GITheory.Auxiliary.Radical.Normalize
public import GITheory.Auxiliary.Radical.Origin

@[expose] public section

/-!
# Matched pairs of normalizers

The two units P and B multiply in the same order. They act on the
original ideal by x ↦ B⁻¹ x P, which reduces to conjugation on the
successive quotient.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable (L : Layer F M)

def motions : Subgroup (Mˣ × Mˣ) where
  carrier := {g | Normalizes L.first g.1 ∧ Normalizes L.second g.2 ∧
    L.before g.1.val = L.before g.2.val}
  one_mem' := ⟨Normalizes.one _,Normalizes.one _,rfl⟩
  mul_mem' {g h} hg hh := ⟨hg.1.mul hh.1,hg.2.1.mul hh.2.1,by
    rw [Prod.fst_mul,Prod.snd_mul,Units.val_mul,Units.val_mul,map_mul,map_mul,hg.2.2,hh.2.2]⟩
  inv_mem' {g} hg := by
    let j := Units.map L.before.toMonoidHom
    have he : j g.1 = j g.2 := Units.ext hg.2.2
    refine ⟨hg.1.inverse,hg.2.1.inverse,?_⟩
    change (j g.1⁻¹).val = (j g.2⁻¹).val
    rw [map_inv,he,map_inv]

abbrev P : L.motions →* Mˣ := (MonoidHom.fst Mˣ Mˣ).comp L.motions.subtype
abbrev B : L.motions →* Mˣ := (MonoidHom.snd Mˣ Mˣ).comp L.motions.subtype
def image : L.motions →* (W M)ˣ := (Units.map (bar F).toMonoidHom).comp L.P

variable (g : L.motions)

theorem P_normal : Normalizes L.first (L.P g) := g.property.1
theorem B_normal : Normalizes L.second (L.B g) := g.property.2.1
theorem agree : L.before (L.P g).val = L.before (L.B g).val := g.property.2.2
theorem agree_inv : L.before ((L.P g)⁻¹).val = L.before ((L.B g)⁻¹).val := by
  simpa only [map_inv] using L.agree g⁻¹

theorem image_P : (L.image g).val = bar F (L.P g).val := rfl
theorem image_B : (L.image g).val = bar F (L.B g).val := L.project (L.agree g)

def conjugate (r : L.matched) : L.matched :=
  ⟨(((L.P g)⁻¹).val*r.val.1*(L.P g).val,((L.B g)⁻¹).val*r.val.2*(L.B g).val),
    (L.P_normal g).backward _ r.property.1,(L.B_normal g).backward _ r.property.2.1,by
      change L.before (_ * _ * _) = L.before (_ * _ * _)
      rw [map_mul,map_mul,map_mul,map_mul,L.agree_inv,L.agree,r.property.2.2]⟩

theorem conjugate_back (r : L.matched) : L.conjugate g (L.conjugate g⁻¹ r) = r := by
  apply Subtype.ext
  apply Prod.ext <;> simp only [conjugate,map_inv,inv_inv,mul_assoc,Units.inv_mul,mul_one,
    Units.inv_mul_cancel_left]

theorem read_image (r : L.matched) : L.proj (L.conjugate g r) =
    ((L.image g)⁻¹).val * L.proj r * (L.image g).val := by
  rw [proj_fst]
  change bar F (_*_*_) = _
  rw [map_mul,map_mul]
  rfl

theorem normalize : Normalizes L.base (L.image g) := by
  constructor
  · rintro _ ⟨r,rfl⟩
    have he := L.read_image g⁻¹ r
    rw [map_inv,inv_inv] at he
    exact ⟨L.conjugate g⁻¹ r,he⟩
  · rintro _ ⟨r,rfl⟩
    exact ⟨L.conjugate g r,L.read_image g r⟩

theorem thin_conjugate {r : L.matched} (hr : r ∈ L.thin) : L.conjugate g r ∈ L.thin := by
  change L.proj r = 0 at hr
  change L.proj _ = 0
  rw [read_image,hr,mul_zero,zero_mul]

end Layer

end GI.Auxiliary.Radical
