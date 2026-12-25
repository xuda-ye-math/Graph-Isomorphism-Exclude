module

public import GIReduce.LogSquared.Coordinates.FixedKernel

@[expose] public section

/-! # Why the generated equalizer tests the entire complementary action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.SingleExponential GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Affine Module
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    (hi : compress C i) (B : Finset (letters C i hi))

namespace Physical

/-- A comparison list for the correctness argument only. The actual rows are
constructed by adjoining the lifted stabilizer generators. -/
private theorem cover_exists :
    ∃ L, Partial.Covers (C.readActive i) (alternatingSlot C i hi).ρ (Alternating.unused B) L := by
  classical
  let f := fun g : Alternating.unused B => C.readActive i
    ((alternatingSlot C i hi).ρ.act g.val).toLinearMap
  refine ⟨Finset.univ.toList.map f,?_,?_⟩
  · intro X hX
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hX
    exact ⟨_,g.property,1,by rw [Units.val_one,one_smul]⟩
  · intro g hg
    exact ⟨f ⟨g,hg⟩,List.mem_map_of_mem (by simp),1,by rw [Units.val_one,one_smul]⟩

variable [Nontrivial N.V]

theorem represents (hb : B.card = Nat.card (letters C i hi) ∨
    B.card + 5 ≤ Nat.card (letters C i hi)) :
    Partial.Represents (C.readActive i) (Alternating.kernel (alternatingSlot C i hi).ρ B)
      (kernelRows C i hi B) (ZMod p) := by
  obtain ⟨L,hL⟩ := cover_exists C i hi B
  have h1 : C.readActive i 1 = 1 := by
    rw [Frame.Chief.readActive,map_one]
    rfl
  have he : kernelRows C i hi B = Partial.equalizer N.coords.endomorphisms (C.activeAlgebra i) L := by
    refine Partial.equalizer_generated (C.readActive i) (alternatingSlot C i hi).ρ
      (C.readActive_mul i) h1 ((fixedUpper C i hi B).map (upperLetters C i hi))
      (matrices C i hi B) ?_ ?_ (C.readActive_injective i) _ _ _ (C.activeRows_span i) ?_
    · intro X hX
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hX
      exact ⟨_,List.mem_map_of_mem (f := upperLetters C i hi) hg,scaled C i hi g⟩
    · intro x hx
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
      exact ⟨_,List.mem_map_of_mem hg,scaled C i hi g⟩
    · erw [fixedUpper_image C i hi B]
      exact hL
  rw [he]
  have := GI.Vector.Coordinates.Alternating.perfect B hb
  exact Partial.represents_equalizer (H := alternatingGroup (letters C i hi))
    (C.readActive i) (C.readActive_injective i)
    (C.readActive_mul i) _ (Alternating.unused B) _ N.coords.endomorphisms _ (C.activeRows_span i) hL

end Physical

end GI.LogSquared.Coordinates.Native
end
