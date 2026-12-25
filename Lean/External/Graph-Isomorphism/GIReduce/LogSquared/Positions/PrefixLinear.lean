module

public import GIReduce.LogSquared.Positions.PrefixNative
public import GIReduce.Position.Batches.Mixed.Effective

@[expose] public section

/-!
# The scalar node using the solvable linear algorithm in prime-field coordinates
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] [DecidableEq G] [Fintype ι]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V) {r n : ℕ} (h : LinearLayout A w u r p) (main : CFSG)
    (s : List A.ambient) (b : Basis (Fin n) F V) (x y : V)
    (E : Choices D (D.context M) x)
    (supplies : ∀ t : D.subgroup s, ∀ B J : Short A w u r, ∀ q,
      Supply D (namedMap D (D.subgroup s).subtype) (D.context M) x y t.val B J q)

variable [Finite F] {c e : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
  (basis : Basis (Fin e) (ZMod c) F)

def linearService :
    LinearReplies D (namedMap D (D.subgroup s).subtype) (named D (D.subgroup s).subtype)
      (F := F) (V := V)
      ((D.subgroup s).subtype_injective.comp (naming D (D.subgroup s).subtype).subtype_injective)
      h main :=
  fun _ q => (Operations.ofFieldBasis.{0} D.lifted.Point basis).linear q

def fromComparisons (hp : Provided D M h s x y E supplies) :
    (D.node M h s b x y).Result :=
  scalarNode D M h main s b x y E supplies (linearService D h main s basis) hp

end Chart

end Mixed
end GI.LogSquared.Positions
end

