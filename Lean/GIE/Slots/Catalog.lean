module

public import GIE.Slots.Field
public import GIE.Slots.Forms
public import GIE.Slots.Powers
public import GITheory.FPT.Scale
public import GITheory.Vector.Affine.Principal.Pairs

@[expose] public section

/-!
# A uniform cross-characteristic estimate for every simple slot

The number k is fixed before the instance. It does not depend on the
input characteristic, the representation dimension or the group.
-/

noncomputable section

namespace GIE.Slots

open GI GI.Simple Module

def exponent := max (4 * 248^2) GI.CFSG.Scale.factor

variable {T K R : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
  [Field K] [Ring R] [Algebra K R] [Module.Finite K R] {d : ℕ}

omit [Finite T] [Group.IsPerfect T] in
theorem root_index (h : Roots T d) (e : ExceptionalModel T) :
    minIndex T ≤ d^(248^2) := by
  apply minIndex_le_card.trans
  rcases e.bounded with he | ⟨F,_,_,he,hr⟩
  · exact he.trans (Nat.pow_le_pow_left ((by decide : 2 ≤ 4).trans h.four) _)
  · exact he.trans (Nat.pow_le_pow_left (h.field F hr) _)

theorem simple_index (main : GI.CFSG) (f : T →* R) (hi : Function.Injective f)
    (ht : (Nat.card T : K) ≠ 0) (hd : 2 ≤ d) (hn : finrank K R ≤ d^2) :
    minIndex T ≤ d^exponent := by
  have h : Roots T (d^4) := by
    refine ⟨fourth_lower hd,?_⟩
    intro F _ _ hr
    exact (field_size f hi ht (by decide) hr).trans
      ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 1).trans (square_absorb hd))
  have hl : 4 * 248^2 ≤ exponent := le_max_left _ _
  rcases main.alternatives T with ((⟨n,_,⟨e⟩⟩|hc|he)|hs)
  · have h₁ := GI.Vector.Affine.Slots.alternating_le K (f.comp e.symm.toMonoidHom)
      (hi.comp e.symm.injective)
    exact ((alternDegree e).trans (five_absorb hd (h₁.trans hn))).trans
      (Nat.pow_le_pow_right (by omega) ((by decide : 6 ≤ 4 * 248^2).trans hl))
  · exact transfer_power hd (h.classicalFamily hc) ((by decide : 4*40 ≤ 4*248^2).trans hl)
  · exact transfer_power hd (root_index h he) hl
  · exact minIndex_le_card.trans (hs.binary_order.trans
      ((Nat.pow_le_pow_left hd _).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))

end GIE.Slots
