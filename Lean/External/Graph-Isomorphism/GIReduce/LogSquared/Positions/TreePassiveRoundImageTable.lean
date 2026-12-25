module

public import GIReduce.LogSquared.Positions.TreePassiveRoundImageStop

@[expose] public section

/-!
# Build each image table with equality tested in the original permutation domain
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

def imageEqual (i : I) : DecidableEq (liftImage π depthX i) :=
  let _ := residualEqual π D s hs tabs
  inferInstanceAs (DecidableEq {x // x ∈ liftImage π depthX i})

def imageTable (i : I) : CoverTable (liftImage π depthX i) :=
  let _ := imageEqual π D s hs tabs i
  { rows := words (liftSeeds π D s hs tabs i) (imageFuel tabs i k)
    all x := (complete (imageFuel_bounds (X := X) π tabs hp models kernel i) _ x).mpr
      (by rw [liftSeeds_top]; trivial)
    unique := nodup _ _ }

def imageCharge (k : ℕ) (i : I) :=
  let _ := imageEqual π D s hs tabs i
  wordsCharge (liftSeeds π D s hs tabs i) (imageFuel tabs i k)

include kernel hp in
theorem image_work {W : ℕ} (hw : 32 ≤ W) (hd : depthX ≤ W)
    (i : I) (ht : imageFuel tabs i k ≤ W) :
    imageCharge π D s hs tabs k i ≤ W^9 := by
  let _ := imageEqual π D s hs tabs i
  exact words_charge_bound hw ((imageFuel_bounds (X := X) π tabs hp models kernel i).trans ht)
    ((liftSeeds_size π D s hs tabs i).trans hd) ht

end Passive

end Mixed
end GI.LogSquared.Positions
end

