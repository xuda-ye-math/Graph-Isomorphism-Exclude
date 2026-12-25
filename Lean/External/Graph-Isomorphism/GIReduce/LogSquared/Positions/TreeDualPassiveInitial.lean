module

public import GIReduce.LogSquared.Positions.TreeDualPassiveLocal

@[expose] public section

/-!
# A terminal passive call on the positive factors at the enlarged radius
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function
variable {p r : ℕ} {I : Type} (B : I → PassiveFactor p r)

variable [Fintype I] [Fintype (Supported B)] {s W : ℕ}

abbrev positiveFactors (i : Supported B) := B i.val

def terminalRadius (r W : ℕ) := max r (Nat.clog 2 (W+2))

theorem positive_count (hw : (∑ i, passiveWidth (B i)) ≤ W) :
    Fintype.card (Supported B) + 1 ≤ 2^(terminalRadius r W) :=
  calc
    _ ≤ W+2 := Nat.add_le_add ((supported_count B).trans hw) (by decide)
    _ ≤ _ := (Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

def terminalFamily (hr : 0 < r) (hw : (∑ i, passiveWidth (B i)) ≤ W) :
    InitialFamily p (terminalRadius r W) smallRate where
  I := Supported B
  eq := Classical.typeDecidableEq _
  T i := (B i.val).G
  points _ := Fintype.ofFinite _
  equal _ := Classical.typeDecidableEq _
  L := localFactors (positiveFactors B)
  fields i := (B i.val).scalars
  prime i := (B i.val).characteristic
  faithful := local_faithful _
  positive := lt_of_lt_of_le hr (le_max_left _ _)
  count := positive_count B hw
  width i := (B i.val).fits.trans (le_max_left _ _)
  order := order_at _ (le_max_left _ _)
  small := passive_at _ (le_max_left _ _)

theorem terminal_width (hr : 0 < r) (hw : (∑ i, passiveWidth (B i)) ≤ W) :
    (terminalFamily B hr hw).widthSum = ∑ i, passiveWidth (B i) :=
  supported_mass B

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

