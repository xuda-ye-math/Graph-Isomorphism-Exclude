module

public import GITheory.Table.Fixed.Transversal

@[expose] public section

/-!
# The conjugation action on the numbered section

Lookup compares quotient codes and returns the position of a lift. If
the section is abelian the resulting action kills U. Thus recursing on
the new rows skips the current factor. The point map may have repeats.
-/

namespace GI.Tables.Fixed.Transversal

open GI.ChiefStep

variable {G X : Type} [Group G] {B U : Subgroup G} [B.Normal] (L : Transversal B U)

def codes := L.reps.map (QuotientGroup.mk' B)

theorem code_mem (g : G) (hg : g ∈ U) : QuotientGroup.mk' B g ∈ L.codes := by
  obtain ⟨r, hr, he⟩ := L.covers g hg
  exact List.mem_map.mpr ⟨r, hr, he⟩

variable [DecidablePred (· ∈ B)]

def lookup (g : G) (hg : g ∈ U) : L.Index :=
  ⟨L.codes.idxOf (QuotientGroup.mk' B g), by
    have h := List.idxOf_lt_length_iff.mpr (L.code_mem g hg)
    rwa [codes, List.length_map] at h⟩

theorem lookup_code (g : G) (hg : g ∈ U) :
    QuotientGroup.mk' B (L.atIndex (L.lookup g hg)) = QuotientGroup.mk' B g := by
  have h := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (L.code_mem g hg))
  simp only [codes, List.getElem_map] at h
  exact h

variable [hu : U.Normal]

def conjugate (i : L.Index) (g : G) : L.Index :=
  L.lookup (g⁻¹ * L.atIndex i * g) (by
    simpa only [inv_inv] using hu.conj_mem _ (L.mem i) g⁻¹)

theorem conjugate_code (i : L.Index) (g : G) :
    (L.code (L.conjugate i g)).val =
      (QuotientGroup.mk' B g)⁻¹ * (L.code i).val * QuotientGroup.mk' B g := by
  simp only [conjugate, code, L.lookup_code, map_mul, map_inv]

def action : RightAction G L.Index where
  act := L.conjugate
  act_one i := L.injective (Subtype.ext (by
    rw [conjugate_code, map_one, inv_one, one_mul, mul_one]))
  act_mul i g h := L.injective (Subtype.ext (by
    rw [conjugate_code, conjugate_code, conjugate_code, map_mul, mul_inv_rev]
    simp only [mul_assoc]))

theorem kernel [IsMulCommutative (sectionGroup B U)] : U ≤ L.action.toPerm.ker := by
  intro g hg
  apply (L.action.ker_iff_fixed g).mpr
  intro i
  let a : sectionGroup B U := ⟨QuotientGroup.mk' B g, g, hg, rfl⟩
  have hc : (L.code i).val * a.val = a.val * (L.code i).val :=
    congrArg Subtype.val ((isMulCommutative_iff.mp inferInstance) (L.code i) a)
  apply L.injective
  apply Subtype.ext
  rw [action]
  change (L.code (L.conjugate i g)).val = _
  rw [conjugate_code]
  change a.val⁻¹ * _ * a.val = _
  rw [mul_assoc, hc, inv_mul_cancel_left]

variable (ρ : RightAction G X) (hb : B ≤ ρ.toPerm.ker)

omit hu [DecidablePred (· ∈ B)] in
theorem act_eq_of_code (hb : B ≤ ρ.toPerm.ker) (x : X) {a b : G}
    (he : QuotientGroup.mk' B a = QuotientGroup.mk' B b) : ρ.act x a = ρ.act x b := by
  have h : a * b⁻¹ ∈ B := by
    rw [← QuotientGroup.ker_mk' B, MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  have hf := (ρ.ker_iff_fixed _).mp (hb h) x
  rw [ρ.act_mul] at hf
  exact ((ρ.act_eq_iff _ _ _).mp hf).symm.trans (by rw [inv_inv])

omit hu in
include hb in
theorem act_lookup (x : X) (g : G) (hg : g ∈ U) :
    ρ.act x (L.atIndex (L.lookup g hg)) = ρ.act x g :=
  act_eq_of_code ρ hb x (L.lookup_code _ _)

include hb in
theorem equivariant (x : X) (g : G) (hg : ρ.act x g = x) (i : L.Index) :
    ρ.act x (L.atIndex (L.action.act i g)) = ρ.act (ρ.act x (L.atIndex i)) g := by
  have he : ρ.act x g⁻¹ = x := (ρ.act_eq_iff _ _ _).mp hg
  simp only [action, conjugate]
  rw [act_lookup L ρ hb, ρ.act_mul, ρ.act_mul, he]

end GI.Tables.Fixed.Transversal
