module

public import GIReduce.LogSquared.Positions.SpanPlan

@[expose] public section

/-!
# Only product subspace comparisons and the reached light children remain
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

abbrev ProductSolver (r : ℕ) :=
  ∀ B : Short A w u r, ∀ W, ProductSpan D (D.context M) (spaceAt D (D.context M) x B) W

variable (solver : ProductSolver D M x r)

def atSite (t : D.subgroup s) (B J : Short A w u r)
    (q : GeneratorCoset (naming D (D.subgroup s).subtype)) :=
  let η := namedMap D (D.subgroup s).subtype
  byProducts D h s B (D.context M) (spaceAt D (D.context M) x B)
    (targetSpace D (D.context M) y t.val J) (η q.rep*t.val)

abbrev LightSolver :=
  ∀ t ∈ liveNames D h s, ∀ B J, ∀ q ∈ liveBranches D h s B J,
    AfterSpan D (namedMap D (D.subgroup s).subtype) (D.context M) x y (ones D (D.context M) x)
      t.val B J q (D.pulled M).disjoint ((atSite D M h s x y t B J q).run (solver B))

variable (child : LightSolver D M h s x y solver)

def twoServices : Source D M h s x y :=
  fun t ht B J q hq =>
    ⟨(atSite D M h s x y t B J q).run (solver B),child t ht B J q hq⟩

variable [Finite F] {c e : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
    (basis : Basis (Fin e) (ZMod c) F)

def fromTwo : (D.node M h s b x y).Result :=
  reduceScalar D M h main s b x y (twoServices D M h s x y solver child) basis

end Chart

end Mixed
end GI.LogSquared.Positions
end

