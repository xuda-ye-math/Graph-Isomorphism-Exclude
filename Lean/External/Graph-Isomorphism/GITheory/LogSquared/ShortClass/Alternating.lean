module

public import GITheory.LogSquared.ShortClass.Paired
public import GITheory.Group.Classification.Size

@[expose] public section

/-!
# A three-cycle in the alternating case

The three ordered letters determine every conjugate, including
when the action used to specify the degree is not the natural one.
-/

set_option autoImplicit false
namespace GI.LogSquared.ShortClass
open Matrix GI.ClassicalGroup GI.Simple GI.LogSquared.Models
open scoped MatrixGroups

variable {T : Type} [Group T] {d : ℕ}
open Equiv

theorem alternating (h : NaturalAlternating T) (hd : EmbedsSym d T) :
    Has T (d ^ orderPower) := by
  obtain ⟨n,hn,⟨e⟩⟩ := h
  have hnd := alt_degree_le (by omega) e hd
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  let z : Fin n := ⟨2,by omega⟩
  have hc := Equiv.Perm.isThreeCycle_swap_mul_swap_same
    (by simp [x,y] : x ≠ y) (by simp [x,z] : x ≠ z) (by simp [y,z] : y ≠ z)
  let t : alternatingGroup (Fin n) := ⟨_,hc.mem_alternatingGroup⟩
  have ht : t ≠ 1 := fun h => hc.isCycle.ne_one (congrArg Subtype.val h)
  refine ⟨e.symm t,(map_ne_one_iff e.symm e.symm.injective).mpr ht,?_⟩
  rw [← class_image e.symm,Set.ncard_image_of_injective _ e.symm.injective]
  let R := fun p : Fin n × Fin n × Fin n => swap p.1 p.2.1 * swap p.1 p.2.2
  have hs : Subtype.val '' (conjugatesOf t) ⊆ Set.range R := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨g,rfl⟩ := isConj_iff.mp hu
    let f := g.val
    refine ⟨(f x,f y,f z),?_⟩
    change _ = f * (swap x y * swap x z) * f⁻¹
    rw [← mul_assoc,mul_swap_eq_swap_mul f x y,mul_assoc (swap _ _) f,mul_swap_eq_swap_mul f x z,
      ← mul_assoc,mul_assoc _ f,mul_inv_cancel,mul_one]
  rw [← Set.ncard_image_of_injective _ (Subtype.val_injective)]
  refine (Set.ncard_le_ncard hs).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ,Nat.card_prod,Nat.card_prod,Nat.card_fin,← sq,← pow_succ']
  exact (Nat.pow_le_pow_left hnd _).trans (Nat.pow_le_pow_right (by omega)
    ((by decide : 3 ≤ 2*248^2).trans (le_max_left _ _)))

end GI.LogSquared.ShortClass
