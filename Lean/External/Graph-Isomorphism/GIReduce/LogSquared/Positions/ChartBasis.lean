module

public import GIReduce.LogSquared.Positions.ScalarSpan

@[expose] public section

/-!
# A computed basis for every test algebra of a scalar batch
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

attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq
variable [DecidableEq X] [Fintype ι]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) (B : Finset (Light A w u)) (U : Submodule F V)
    (l : List (R.batchGroup (batch D B) U)) (hl : listGroup l = ⊤)
    {r : ℕ} (h : LinearLayout A w u r p) (hc : B.card ≤ limit r (level u))
    (v : (globalHeavy D).Frame) (hv : (globalHeavy D).length v ≤ 4*r)
    (i : Option (Heavy A w u))

omit [Fintype ι] in
theorem span_names (g : R.batchGroup (batch D B) U) (x : Heavy A w u) :
    g.val.val.outer x.val = x.val := main_names D (embed D R B U g) x

def rowList (r : ℕ) :=
  rowGens D (R.batchGroup (batch D B) U).subtype (span_names D R B U)
    (R.batchGroup (batch D B) U).subtype_injective l hl v i r

include h hc hv in
theorem rowList_generated :
    listGroup (rowList D R B U l hl v i r) = localRow D R B U v i :=
  (row_output D (R.batchGroup (batch D B) U).subtype (span_names D R B U)
    (R.batchGroup (batch D B) U).subtype_injective l hl h v i hc
    (fun g => g.property.1) hv).1.generated

variable [DecidableEq F] (E : R.Corrections (batch D B) U) {k : ℕ} (b : Basis (Fin k) F U)

include h hc hv in
theorem scalar_rows :
    let vs := Scalar.coordinates E b (rowList D R B U l hl v i r)
    vs.length ≤ k*k ∧ LinearIndependent F vs.get ∧
      rowSpan F vs = (E.testAlgebra (localRow D R B U v i)).toSubmodule :=
  Scalar.basis_rows E b _ (rowList_generated D R B U l hl h hc v hv i)

def basis (h : LinearLayout A w u r p) (hc : B.card ≤ limit r (level u))
    (hv : (globalHeavy D).length v ≤ 4*r) :
    Basis (Fin (Scalar.coordinates E b (rowList D R B U l hl v i r)).length)
      F (E.testAlgebra (localRow D R B U v i)) :=
  let hs := scalar_rows D R B U l hl h hc v hv i E b
  rowsBasis _ hs.2.2 hs.2.1

end Chart

end Mixed
end GI.LogSquared.Positions
end

