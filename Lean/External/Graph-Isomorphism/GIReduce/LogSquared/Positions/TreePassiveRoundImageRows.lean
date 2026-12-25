module

public import GIReduce.LogSquared.Positions.TreePassiveRoundLinkedAxes

@[expose] public section

/-!
# All comparison generators from the old generators, the simple tables and the scanned models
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
local notation "links" => axisLinks π D s hs tabs hp models kernel
local notation "defect" => defectList π D s hs tabs

def radLinks : List (B × π.ker) :=
  (fullList π.ker (freezeAxes π D s tabs Finset.univ.toList)
    (allAxes_eq π D s hs tabs)).map fun g => (g.val,g)

local notation "rad₁" => radLinks π D s hs tabs

omit [∀ i, Group.IsPerfect (T i)] [Finite B] [DecidableEq I] in
theorem radLinks_top : listGroup ((rad₁).map Prod.snd) = ⊤ := by
  rw [radLinks,List.map_map,show Prod.snd ∘ (fun g : π.ker => (g.val,g)) = id from rfl,List.map_id]
  exact fullList_eq _ _ _

omit [∀ i, Group.IsPerfect (T i)] [Finite B] [DecidableEq I] in
theorem radLinks_size : (rad₁).length ≤ depthX := by
  rw [radLinks,List.length_map,fullList,liftList_length]
  exact freezeAxes_size _ _ _ _ _

local notation "rows₁" => joinRows Finset.univ.toList links rad₁

theorem imageRows_match (x : B × Paired.product pairs π.ker) (hx : x ∈ rows₁) :
    red₁ x.1 = prod₁ x.2 := by
  refine joinRows_match pairs axes red₁ _ links rad₁
    (axisLinks_match π D s hs tabs hp models kernel) ?_ x hx
  intro e he
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp he
  rfl

theorem imageRows_top : listGroup ((rows₁).map Prod.snd) = ⊤ :=
  joinRows_top _ links rad₁ (by simp) (axisLinks_top π D s hs tabs hp models kernel)
    (radLinks_top π D s hs tabs)

omit [∀ i, Group.IsPerfect (T i)] [Finite B] in
theorem leftKernel_list : listGroup defect = (red₁).ker := by
  rw [reduceAxes,QuotientGroup.ker_mk',defectList_eq]

def imageRows := coverRows rows₁ defect

theorem imageRows_eq :
    listGroup (imageRows π D s hs tabs hp models kernel) = bridge red₁ prod₁ :=
  coverRows_eq red₁ prod₁ rows₁ defect (imageRows_match π D s hs tabs hp models kernel)
    (imageRows_top π D s hs tabs hp models kernel) (leftKernel_list π D s hs tabs)

end Passive

end Mixed
end GI.LogSquared.Positions
end

