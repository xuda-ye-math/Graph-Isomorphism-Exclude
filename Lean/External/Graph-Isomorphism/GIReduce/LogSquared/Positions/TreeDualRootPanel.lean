module

public import GIReduce.LogSquared.Positions.TreeDualRootFamily

@[expose] public section

/-!
# The first panel uses faithful actions and an empty inherited kernel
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
open Module GI.LogSquared.Models
variable {p r : ℕ} (A : RootFamily p r)

def threshold := 64 * Named.orderRate
def RootFamily.limits := limitsAt r threshold (r^2) A.amount

abbrev finiteBasis (F V : Type) [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] [Finite F] : Fintype V :=
  let _ := Fintype.ofFinite F
  Fintype.ofEquiv _ (Module.finBasis F V).equivFun.symm.toEquiv

def RootFamily.panel : Panel A.limits where
  I := A.I
  T := A.T
  L := A.L
  fields := A.fields
  vectors i := finiteBasis (A.L.E i) (A.L.V i)
  vecEq i := Classical.typeDecidableEq _
  forms i := finiteBasis (A.L.E i) (Dual (A.L.E i) (A.L.V i))
  formEq i := Classical.typeDecidableEq _
  u i := Nat.clog 2 (Nat.card (A.T i))
  w i := 33 * A.L.bits i
  size i := Nat.le_pow_clog (by decide) _
  periods := A.period
  cap i := (A.order_term i).trans ((Nat.mul_le_mul (A.dim_le i) (A.width i)).trans_eq
    (pow_two _).symm)
  width := A.width
  count := A.count

def RootFamily.atlas : Atlas A.panel p r where
  slots := fun (i : A.I) =>
    let _ := A.prime i
    faithfulSlot (G := A.T i) (Test.matrix (A.L.act i)) (A.faithful i) (A.width i)
  weights _ := rfl

theorem RootFamily.atlas_width : A.atlas.sum = A.widthSum := rfl

theorem RootFamily.panel_score : A.panel.score = A.score := rfl

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

