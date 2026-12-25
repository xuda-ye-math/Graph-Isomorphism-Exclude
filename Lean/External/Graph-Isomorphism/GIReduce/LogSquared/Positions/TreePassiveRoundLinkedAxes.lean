module

public import GIReduce.LogSquared.Positions.TreePassiveRoundJoinedMap

@[expose] public section

/-!
# Lift generators of every paired position by scanning its table against the terminal list
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.Vector.Source GI.Service GI.LogSquared.Models
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {B I X : Type} [Group B] {T : I → Type} [∀ i, Group (T i)]
    [Fintype I] [DecidableEq I] [∀ i, DecidableEq (T i)]
    [Fintype X] [DecidableEq X] [DecidableEq B]
    (π : B →* ∀ i, T i) (D : Domain B X) (s : List B) (hs : listGroup s = ⊤)
    (tabs : ∀ i, CoverTable (T i))

local notation "depthX" => Fintype.card X^2
attribute [local instance] jointDefect_normal

variable [Finite B] [∀ i, Group.IsPerfect (T i)] (hp : Surjective π)
    {p k : ℕ} {w : I → ℕ} (models : ∀ i, NaturalCover (T i) p (w i))
    (kernel : ∀ i, Nat.card (imageRead π (Fintype.card X^2) i).ker ≤
      Nat.card (models i).field ^ ((models i).dimension*k))
open GI.Faithful.Enumeration

local notation "pairs" => imagePair π D s hs tabs hp models kernel
local notation "axes" => imageAxes π D s hs tabs hp models kernel
local notation "red₁" => reduceAxes π depthX
local notation "prod₁" => imageProduct π D s hs tabs hp models kernel

def axisLinks (i : I) : List (B × (pairs i).position) :=
  let _ := residualEqual π D s hs tabs
  let _ := (pairs i).table
  alignedList red₁ ((axes).link pairs i) (axisList π D s hs tabs i) Finset.univ.toList

theorem axisLinks_match (i : I) (e : B × (pairs i).position)
    (he : e ∈ axisLinks π D s hs tabs hp models kernel i) :
    red₁ e.1 = (axes).link pairs i e.2 := by
  let _ := residualEqual π D s hs tabs
  let _ := (pairs i).table
  exact ((aligned_iff red₁ ((axes).link pairs i) (axisList π D s hs tabs i)
    Finset.univ.toList e.1 e.2).mp he).2.2

theorem axisLinks_top (i : I) :
    listGroup ((axisLinks π D s hs tabs hp models kernel i).map Prod.snd) = ⊤ := by
  let _ := residualEqual π D s hs tabs
  let _ := (pairs i).table
  apply aligned_top _ _ _ _ (by simp)
  rw [axisList_eq,Axial.link,MonoidHom.range_comp,
    MonoidHom.range_eq_top.mpr (pairs i).first_onto,Subgroup.map_top]
  change liftImage π depthX i = (liftImage π depthX i).subtype.range
  rw [Subgroup.range_subtype]

theorem axisLinks_size (i : I) :
    (axisLinks π D s hs tabs hp models kernel i).length ≤
      (depthX+1)*Nat.card (pairs i).position := by
  let _ := residualEqual π D s hs tabs
  let _ := (pairs i).table
  refine (aligned_size _ _ _ _).trans (Nat.mul_le_mul
    (Nat.add_le_add_right (axisList_size π D s hs tabs i) 1) ?_)
  rw [Finset.length_toList,Finset.card_univ,Nat.card_eq_fintype_card]

end Passive

end Mixed
end GI.LogSquared.Positions
end

