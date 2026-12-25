module

public import GITheory.LogSquared.Dense.Dual

@[expose] public section

/-!
# Two additive spaces of large product size pair onto additive generators

A proper additive subgroup Z of the scalars has a nonzero prime-field
functional vanishing on it. The associated pairing would inject the
second space into the annihilator of the first, contradicting the size.
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F : Type} [Field F] {a b k n r t : ℕ}
variable [Finite F] (U W : AddSubgroup (Vec F b)) (Z : AddSubgroup F)

theorem pairing_top (hc : Nat.card F^b < Nat.card U * Nat.card W)
    (h : ∀ u ∈ U, ∀ w ∈ W, u ⬝ᵥ w ∈ Z) : Z = ⊤ := by
  obtain ⟨p,hp⟩ := CharP.exists F
  let _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ := ZMod.algebra F p
  let A := AddSubgroup.toZModSubmodule p U
  let B := AddSubgroup.toZModSubmodule p Z
  have : FiniteDimensional (ZMod p) F := Module.Finite.of_finite
  have : FiniteDimensional (ZMod p) (Vec F b) := Module.Finite.of_finite
  have : Finite (Dual (ZMod p) (Vec F b)) := Module.finite_of_finite (ZMod p)
  by_contra hn
  have hb : B ≠ ⊤ := by
    intro he
    apply hn
    exact top_unique fun x _ => (show x ∈ B by rw [he]; exact Submodule.mem_top)
  obtain ⟨l,hl,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.dualAnnihilator_eq_bot_iff.mp hb)
  have hx (w : W) : probe l w.val ∈ A.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro u hu
    exact (Submodule.mem_dualAnnihilator l).mp hl (u ⬝ᵥ w.val) (h u hu _ w.property)
  have hi := Nat.card_le_card_of_injective
    (fun w : W => (⟨_,hx w⟩ : A.dualAnnihilator))
    (fun _ _ he => Subtype.ext (separates l hne (congrArg Subtype.val he)))
  apply hc.not_ge
  apply (Nat.mul_le_mul_left (Nat.card A) hi).trans
  rw [dual_size,Vec,Nat.card_fun,Nat.card_fin]

end GI.LogSquared.Dense
