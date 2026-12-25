module

public import GIReduce.LogSquared.Positions.BlockPreimage

@[expose] public section

/-!
# Recovering a complete comparison coset over the original label group
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy
variable {F H I : Type} [Field F] [Group H]
variable (D : Centers F H I) (i j : I)
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {L X : Type} [Group L] (π : L →* H) (τ : H → L)
    (ρ : RightAction L X) (x y : I → X)

def localSet (t : H) :=
  {h : upstairs D i π | ρ.act (x i) h.val = ρ.act (y j) (τ t)⁻¹}

variable [DecidableEq I]

def arrowSet (t : H) :=
  {g : L | readArrow D i j (π g) = readArrow D i j t ∧ ρ.act (x i) g = y j}

variable (hτ : Function.RightInverse τ π) (t : H) (ht : D.W.act i t = j)

include ht hτ in
theorem restore_set :
    (fun h => (upstairs D i π).subtype h * τ t) '' localSet D i j π τ ρ x y t =
      arrowSet D i j π ρ x y t := by
  have he : D.W.act i (π (τ t)) = j := by rw [hτ t,ht]
  ext g
  have hh := move_back D i j π ρ (x i) (y j) (τ t) g he
  rw [hτ t] at hh
  exact ⟨fun ⟨h,hm,heq⟩ => hh.mpr ⟨h,heq,hm⟩,
    fun h => (hh.mp h).elim (fun a ha => ⟨a,ha.2,ha.1⟩)⟩

include ht hτ in
def restore [Finite L] (q : Stack.Reply (localSet D i j π τ ρ x y t)) :
    Stack.Reply (arrowSet D i j π ρ x y t) where
  answer := Dispatch.Result.shift (upstairs D i π).subtype (τ t) q.answer
  sound := by
    rw [Dispatch.Result.shift_exact,q.sound,restore_set D i j π τ ρ x y hτ t ht]
  short := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hz
    rw [List.length_map]
    exact (q.short v hv).trans (Subgroup.card_le_card_group _)

end Blocks

end Mixed
end GI.LogSquared.Positions
end

