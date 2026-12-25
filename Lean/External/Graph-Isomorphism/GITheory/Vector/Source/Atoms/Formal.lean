module

public import GITheory.Vector.Source.Atoms.Partition
public import GITheory.Group.Simple.Alternating.Natural

@[expose] public section

/-!
# The formal group of a compressed slot

An element preserves the four ordered subsets exactly when it preserves
their membership patterns. We record its permutations on the nonzero
patterns and its total sign. Given those permutations, the total sign
carries the same information as the sign on the complement.
-/

namespace GI.Vector.Source.Atoms

open Equiv

variable {Ω : Type} [DecidableEq Ω] (B : Fin 4 → Finset Ω)
    (J : Subgroup (Perm Ω))

def stabilizer : Subgroup (Perm Ω) where
  carrier := {g | g ∈ J ∧ ∀ x, pattern B (g x) = pattern B x}
  one_mem' := ⟨J.one_mem,fun _ => rfl⟩
  mul_mem' {g h} hg hh := ⟨J.mul_mem hg.1 hh.1,fun x => (hg.2 (h x)).trans (hh.2 x)⟩
  inv_mem' {g} hg := ⟨J.inv_mem hg.1,fun x => by
    have he := hg.2 (g⁻¹ x)
    rw [← Perm.mul_apply,mul_inv_cancel,Perm.one_apply] at he
    exact he.symm⟩

theorem mem_stabilizer (g : Perm Ω) :
    g ∈ stabilizer B J ↔ g ∈ J ∧ ∀ i x, g x ∈ B i ↔ x ∈ B i := by
  constructor
  · intro h
    refine ⟨h.1,fun i x => ?_⟩
    simpa only [pattern,decide_eq_decide] using congrFun (h.2 x) i
  · rintro ⟨hg,he⟩
    exact ⟨hg,fun x => funext fun i => by simp only [pattern,he]⟩

def coordinate (c : Color) : stabilizer B J →* Perm (Atom B c) where
  toFun g := g.val.subtypePerm (p := fun x => pattern B x = c.val)
    (fun x => by rw [g.property.2 x])
  map_one' := Perm.ext fun _ => rfl
  map_mul' _ _ := Perm.ext fun _ => rfl

abbrev Ambient := (∀ c : Color, Perm (Atom B c)) × ℤˣ

variable [Fintype Ω]

def read : stabilizer B J →* Ambient B :=
  (MonoidHom.pi (coordinate B J)).prod (Perm.sign.comp (stabilizer B J).subtype)

abbrev formal := (read B J).range

def toFormal : stabilizer B J →* formal B J := (read B J).rangeRestrict

theorem toFormal_surjective : Function.Surjective (toFormal B J) := (read B J).rangeRestrict_surjective

theorem read_atom (g : stabilizer B J) (c : Color) (x : Atom B c) :
    ((read B J g).1 c x).val = g.val x.val := rfl

theorem read_sign (g : stabilizer B J) : (read B J g).2 = Perm.sign g.val := rfl

theorem ker_iff (g : stabilizer B J) :
    toFormal B J g = 1 ↔ Perm.sign g.val = 1 ∧ ∀ x ∈ letters B, g.val x = x := by
  constructor
  · intro h
    have he : read B J g = 1 := congrArg Subtype.val h
    refine ⟨congrArg Prod.snd he,?_⟩
    intro x hx
    let c : Color := ⟨pattern B x,(mem_letters B _).mp hx⟩
    exact congrArg (fun y : Ambient B => (y.1 c ⟨x,rfl⟩).val) he
  · rintro ⟨hs,hf⟩
    apply Subtype.ext
    refine Prod.ext (funext fun c => Perm.ext fun x => Subtype.ext ?_) hs
    exact hf _ ((mem_letters B _).mpr (x.property.symm ▸ c.property))

theorem ker_support (g : stabilizer B J) :
    toFormal B J g = 1 ↔ ∃ x : alternatingGroup Ω, x.val = g.val ∧
      ∀ i, x ∈ Alternating.onLetters (B i)ᶜ := by
  rw [ker_iff]
  constructor
  · rintro ⟨hs,hf⟩
    refine ⟨⟨g.val,Perm.mem_alternatingGroup.mpr hs⟩,rfl,fun i => ?_⟩
    apply Alternating.mem_onLetters.mpr
    intro x hx
    rw [Finset.mem_compl]
    exact fun hm => Perm.mem_support.mp hx
      (hf x (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hm⟩))
  · rintro ⟨x,hx,h⟩
    refine ⟨by rw [← hx]; exact Perm.mem_alternatingGroup.mp x.property,?_⟩
    intro y hy
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hy
    rw [← hx,← Perm.notMem_support]
    exact fun hm => Finset.mem_compl.mp (Alternating.mem_onLetters.mp (h i) hm) hi

theorem order : Nat.card (formal B J) ≤ 2 * (letters B).card.factorial := by
  have hh := Nat.card_le_card_of_injective _ (Perm.sigmaCongrRightHom_injective
    (β := Atom B))
  rw [Nat.card_perm,Nat.card_congr (unionEquiv B),Nat.card_eq_fintype_card (α := ↥(letters B)),
    Fintype.card_coe] at hh
  refine (Subgroup.card_le_card_group (formal B J)).trans ?_
  rw [Nat.card_prod,mul_comm,Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int]
  exact Nat.mul_le_mul_left _ hh

theorem section_aut (h : 7 ≤ Nat.card Ω) :
    IsSection (MulAut (alternatingGroup Ω)) (formal B J) :=
  (IsSection.of_maps (stabilizer B J).subtype (stabilizer B J).subtype_injective
    (toFormal B J) (toFormal_surjective B J)).along_injective _ (Alternating.conjugation_bijective h).injective

end GI.Vector.Source.Atoms
