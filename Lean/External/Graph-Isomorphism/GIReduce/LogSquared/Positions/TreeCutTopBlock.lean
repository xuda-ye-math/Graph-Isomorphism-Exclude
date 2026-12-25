module

public import GIReduce.LogSquared.Positions.TreeCutTopSpec

@[expose] public section

/-!
# Projection of the corrected action onto a single matrix block
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections MulOpposite
variable {C F G : Type} [Ring C] [Field F] [Group G] [Algebra F C] [Module.Finite F C]
    (M : Layer Cᵐᵒᵖ F G)
variable [Finite F] [Finite G]
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {J : Type}
variable (b : J → BlockForm p G) (D : ChartData M b) [DecidableEq J]

def rowAt (i : J) (v : bandImage M) := D.E v i

def takeOne (i : J) (x : RowsOf (b i)) : bandFibre M :=
  D.l.lift (D.E.symm (Pi.single i x))

omit [Module.Finite F C] in
theorem take_right (i : J) :
    Function.RightInverse (takeOne M b D i) (readFactor M D.o (rowAt M b D) i) := by
  intro x
  let _ : ∀ i, Module (ZMod p) (RowsOf (b i)) := fun i => rowModule (b i)
  let _ : Module (ZMod p) (bandImage M) :=
    Module.compHom (bandImage M) (algebraMap (ZMod p) F)
  change D.E (topRead M D.o (D.l.lift (D.E.symm (Pi.single i x)))) i = x
  rw [D.l.right _,D.E.apply_symm_apply,Pi.single_eq_same]

def blockAction := factorAction M D.π D.o (rowAt M b D) (fun _ => columnEffect) D.mul D.σ D.hσ
    (formula b) D.rep (takeOne M b D) (take_right M b D)

omit [Module.Finite F C] in
theorem block_rep (i : J) (x : RowsOf (b i)) (g : G) :
    (blockAction M b D i).act x (D.σ g) = formula b i x g :=
  factor_rep M D.π D.o (rowAt M b D) (fun _ => columnEffect) D.mul D.σ D.hσ
    (formula b) D.rep (takeOne M b D) (take_right M b D) i x g

end Cut

end Mixed
end GI.LogSquared.Positions
end

