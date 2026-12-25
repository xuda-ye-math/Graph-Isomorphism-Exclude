module

public import GIReduce.LogSquared.Positions.TreeCutCornerArray

@[expose] public section

/-!
# The band image is a module over the computed product of blocks
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]
open GI.FiniteAlgebra.Transport Blocks.Sections
variable {G : Type} [Group G] [Algebra F A] (M : Layer A F G)
    (c : RingChart F (allowed M))

theorem band_annihilator :
    RingHom.ker c.π ≤ RingHom.ker (Module.toAddMonoidEnd A (bandImage M)) := by
  rw [c.kernel]
  intro a ha
  rw [RingHom.mem_ker]
  apply AddMonoidHom.ext
  intro v
  apply Subtype.ext
  have h : a • v.val ∈ Ring.jacobson A • (⊤ : Submodule A (moduleTop M)) :=
    Submodule.smul_mem_smul ha Submodule.mem_top
  rw [semisimple_top] at h
  exact h

section Descent

variable {S : Type} [Ring S] (q : A →+* S) (hq : Function.Surjective q)
  (Y : Type) [AddCommGroup Y] [Module A Y]
  (hk : RingHom.ker q ≤ RingHom.ker (Module.toAddMonoidEnd A Y))

def descend : S →+* AddMonoid.End Y :=
  RingHom.liftOfSurjective q hq ⟨Module.toAddMonoidEnd A Y,hk⟩

abbrev «over» : Module S Y := Module.compHom Y (descend q hq Y hk)

theorem over_smul (a : A) (y : Y) :
    letI := «over» q hq Y hk
    q a • y = a • y := by
  have he := RingHom.liftOfSurjective_comp q hq
    (C := AddMonoid.End Y) ⟨Module.toAddMonoidEnd A Y,hk⟩
  exact congrArg (fun f : A →+* AddMonoid.End Y => f a y) he

end Descent

abbrev bandOver : Module (frameRing c.b) (bandImage M) :=
  «over» c.π c.onto (bandImage M) (band_annihilator M c)

theorem band_over_smul (a : A) (y : bandImage M) :
    letI := bandOver M c
    c.π a • y = a • y :=
  over_smul c.π c.onto (bandImage M) (band_annihilator M c) a y

theorem band_finite [Finite F] : Finite (bandImage M) := by
  let _ : Finite M.W := Module.finite_of_finite F
  exact Finite.of_surjective (bandProjection M) (band_projection_onto M)

end Cut

end Mixed
end GI.LogSquared.Positions
end

