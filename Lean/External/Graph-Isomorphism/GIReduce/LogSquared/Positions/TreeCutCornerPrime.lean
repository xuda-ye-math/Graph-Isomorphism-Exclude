module

public import GIReduce.LogSquared.Positions.TreeCutCornerRule

@[expose] public section

/-!
# The array bijection is automatically linear over the prime field
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]
variable {J : Type} [DecidableEq J] (b : J → RingFrame F)
variable (s : ∀ i, Pivot (b i)) (i : J)
variable (Y : Type) [AddCommGroup Y] [Module (frameRing b) Y]
variable {G : Type} [Group G]
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] [Finite Y] [Fintype J]
    (r : ∀ j, RowRule b s j Y G)

def forms (j : J) := ruleForm b s j Y p (r j)

def primeParts [Module (ZMod p) Y] :
    letI : ∀ j, Module (ZMod p) (RowsOf (forms b s Y p r j)) :=
      fun j => rowModule (forms b s Y p r j)
    Y ≃ₗ[ZMod p] (∀ j, RowsOf (forms b s Y p r j)) := by
  letI : ∀ j, Module (ZMod p) (RowsOf (forms b s Y p r j)) :=
    fun j => rowModule (forms b s Y p r j)
  let f : Y →+ (∀ j, RowsOf (forms b s Y p r j)) := allParts b s Y
  exact LinearEquiv.ofBijective (f.toZModLinearMap p) (parts_bijective b s Y)

theorem prime_parts_mul [Module (ZMod p) Y] (a : frameRing b) (y : Y) :
    primeParts b s Y p r (a • y) i =
      columnEffect (a i) (show parts b s i Y from primeParts b s Y p r y i) :=
  parts_mul b s i Y a y

end Cut

end Mixed
end GI.LogSquared.Positions
end

