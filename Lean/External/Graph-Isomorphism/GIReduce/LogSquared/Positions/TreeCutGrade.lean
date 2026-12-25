module

public import GIReduce.LogSquared.Positions.TreeCutGradeSize

@[expose] public section

/-!
# Compute a whole aligned grade from a simultaneous system of block coordinates
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {p : ℕ} [Fact p.Prime] {G K : Type} [Group G] [Group K]
open GI.LogSquared.Positions.Mixed.Blocks Blocks.Sections
variable {A F : Type} [Ring A] [Field F] [Algebra F A] [Algebra (ZMod p) F]
    (M : Layer A F G)

structure Grade (p : ℕ) [Fact p.Prime] {A F G : Type} [Ring A] [Field F] [Group G]
    [Algebra F A] [Algebra (ZMod p) F] (M : Layer A F G) where
  J : Type
  [finite : Fintype J]
  [eq : DecidableEq J]
  blocks : J → Component p G
  order : List J
  once : order.Nodup
  full : ∀ i, i ∈ order
  coordinates :
    letI : ∀ i, Module (ZMod p) (arrayOf (blocks i)) := fun i => primeModule (blocks i)
    letI : Module (ZMod p) M.band := Module.compHom M.band (algebraMap (ZMod p) F)
    M.band →ₗ[ZMod p] (∀ i, arrayOf (blocks i))
  onto : Function.Surjective coordinates
  exactSet : componentsSet blocks order = M.labels

attribute [instance] Grade.finite Grade.eq

variable {M} (D : Grade p M)

theorem grade_price [Finite F] :
    componentsCost D.blocks D.order ≤ finrank (ZMod p) F * M.width := by
  let _ : FiniteDimensional F M.band := inferInstanceAs (FiniteDimensional F (M.band.restrictScalars F))
  exact blocks_le D.blocks D.order D.once D.full (F := F) (Z := ↥M.band) D.coordinates D.onto

def gradeNet {L : Type} [Group L] (f : K →* L) : Network p f :=
  collect (fun i => componentNet f (D.blocks i))

abbrev GradeTools (K : Type) [Group K] := ∀ i, Tools (D.blocks i) K

end Cut

end Mixed
end GI.LogSquared.Positions
end

