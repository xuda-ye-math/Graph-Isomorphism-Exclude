module

public import GITheory.Vector.Source.Atoms.Extension

@[expose] public section

/-!
# An executable section of the formal image

The recovered permutation has the prescribed atom restrictions and
total sign. Since the actual local group contains the alternating
group, agreement in sign with any preimage proves membership in it.
The algorithm does not need to search that group.
-/

namespace GI.Vector.Source.Atoms

open Equiv

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] (B : Fin 4 → Finset Ω)
    (J : Subgroup (Perm Ω)) (hJ : alternatingGroup Ω ≤ J)
    (xs : List Ω) (hxs : ∀ x, x ∈ xs)

def recover (a : Ambient B) : Perm Ω :=
  if Perm.sign (plain B a) = a.2 then plain B a else plain B a * flip B xs

theorem recover_atom (a : Ambient B) (c : Color) (x : Atom B c) :
    recover B xs a x.val = (a.1 c x).val := by
  have hx : x.val ∈ letters B := (mem_letters B _).mpr (x.property.symm ▸ c.property)
  unfold recover
  split
  · exact plain_atom B a c x
  rw [Perm.mul_apply,flip_letters B xs _ hx,plain_atom]

theorem recover_preserves (a : Ambient B) (x : Ω) :
    pattern B (recover B xs a x) = pattern B x := by
  unfold recover
  split
  · exact plain_preserves B a x
  rw [Perm.mul_apply,plain_preserves,flip_preserves]

include hxs in
theorem recover_sign (a : formal B J) : Perm.sign (recover B xs a.val) = a.val.2 := by
  unfold recover
  split
  · assumption
  · rename_i h
    have he := (Int.units_eq_one_or ((Perm.sign (plain B a.val))⁻¹ * a.val.2)).resolve_left
      (mt inv_mul_eq_one.mp h)
    rw [map_mul,flip_sign B J xs hxs a h,← he,mul_inv_cancel_left]

include hJ hxs in
theorem recover_mem (a : formal B J) : recover B xs a.val ∈ stabilizer B J := by
  refine ⟨?_,recover_preserves B xs a.val⟩
  have hs := recover_sign B J xs hxs a
  obtain ⟨g,hg⟩ := a.property
  have he : Perm.sign g.val = a.val.2 := congrArg Prod.snd hg
  have hm : recover B xs a.val * g.val⁻¹ ∈ alternatingGroup Ω := by
    rw [Perm.mem_alternatingGroup,map_mul,map_inv,hs,he,mul_inv_cancel]
  exact (J.mul_mem_cancel_right (J.inv_mem g.property.1)).mp (hJ hm)

/-- A list covering the letters suffices, even when the complement has size zero or one. -/
def sectionMap (a : formal B J) : stabilizer B J :=
  ⟨recover B xs a.val,recover_mem B J hJ xs hxs a⟩

theorem section_right : Function.RightInverse (sectionMap B J hJ xs hxs) (toFormal B J) := by
  intro a
  apply Subtype.ext
  exact Prod.ext (funext fun c => Perm.ext fun x => Subtype.ext (recover_atom B xs a.val c x))
    (recover_sign B J xs hxs a)

def numberedSection {n : ℕ} (X : Fin 4 → Finset (Fin n)) (K : Subgroup (Perm (Fin n)))
    (hK : alternatingGroup (Fin n) ≤ K) : formal X K → stabilizer X K :=
  sectionMap X K hK (List.finRange n) List.mem_finRange

theorem numberedSection_right {n : ℕ} (X : Fin 4 → Finset (Fin n))
    (K : Subgroup (Perm (Fin n))) (hK : alternatingGroup (Fin n) ≤ K) :
    Function.RightInverse (numberedSection X K hK) (toFormal X K) :=
  section_right X K hK _ _

end GI.Vector.Source.Atoms
