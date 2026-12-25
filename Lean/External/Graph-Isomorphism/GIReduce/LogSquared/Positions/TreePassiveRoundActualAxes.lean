module

public import GIReduce.LogSquared.Positions.TreePassiveRoundImageTable
public import GIReduce.LogSquared.Positions.TreePassiveRoundBridge

@[expose] public section

/-!
# Assemble the actual paired factors over the quotient by the computed defect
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

def imagePair (i : I) : Paired (T i) p (w i) where
  H := liftImage π depthX i
  eq := imageEqual π D s hs tabs i
  elements := imageTable π D s hs tabs hp models kernel i
  q := imageRead π depthX i
  onto := image_onto π hp depthX i
  central := image_central π depthX i
  model := models i

local notation "pairs" => imagePair π D s hs tabs hp models kernel

theorem imagePair_bound (i : I) : (pairs i).KernelBound k := kernel i

def imageAxes : Axial pairs (residual π depthX) π.ker where
  π := residualRead π depthX
  radical := passiveRadical π depthX
  image := passiveRadical_image π depthX
  put i := (liftImage π depthX i).subtype
  perfect i := liftImage_perfect π depthX i (degree_depth D)
  single i := image_single π depthX i
  silent i := image_silent π depthX i

def imageProduct := (imageAxes π D s hs tabs hp models kernel).alpha pairs

theorem imageProduct_onto : Surjective (imageProduct π D s hs tabs hp models kernel) :=
  (imageAxes π D s hs tabs hp models kernel).alpha_onto pairs

theorem imageProduct_hidden (g : Paired.product pairs π.ker)
    (hg : g ∈ (imageProduct π D s hs tabs hp models kernel).ker) (i : I) :
    g.1 i ∈ center (pairs i).position :=
  (imageAxes π D s hs tabs hp models kernel).hidden pairs g hg i

end Passive

end Mixed
end GI.LogSquared.Positions
end

