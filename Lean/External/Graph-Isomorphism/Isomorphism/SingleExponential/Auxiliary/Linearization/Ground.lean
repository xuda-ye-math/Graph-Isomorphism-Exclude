module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Record
public import Isomorphism.SingleExponential.Auxiliary.Layers.Obstruct
public import GIReduce.Auxiliary.SingleExponential.Linearization.Setup

@[expose] public section

/-!
# The fixed higher-layer comparison at a prepared site

These data need only the record, the index and semisimplicity of
the matched coefficient algebra. Their charged dimension is strictly
smaller than the original job dimension.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Linearization LinearizationRAM
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

namespace LinearizationRAMLayer

abbrev algebraAt {F M : Type} [Field F] [Ring M] [Algebra F M]
    {L : Layer F M} (s : L.Section) : Algebra F s.augmented.ambient := inferInstance

scoped instance baseAlgebra {F M : Type} [Field F] [Ring M] [Algebra F M]
    {L : Layer F M} (s : L.Section) : Algebra F s.augmented.ambient := algebraAt s

end LinearizationRAMLayer

open LinearizationRAMLayer

namespace Equation

variable (k : Equation) (r : k.Ready) (j : ℕ)

abbrev layerAlgebra := (k.sectionAt r j).augmented.ambient

abbrev layerRing : Ring (k.layerAlgebra r j) := inferInstance
abbrev layerAlg := LinearizationRAMLayer.baseAlgebra (k.sectionAt r j)
abbrev residueMultiplication : Ring (k.residueRing r) := inferInstance
abbrev residueAlg : Algebra k.F (k.residueRing r) := inferInstance

theorem layerFinite : Finite (k.sectionAt r j).augmented.ambient := by
  have h := (k.sectionAt r j).finite (k.baseBasis r j).2 (k.layerBasis r j).2 (k.residueBasis r).2
  exact h

abbrev ground (clear : k.Clear r j) :=
  (k.sectionAt r j).setup (k.baseBasis r j).2 (k.layerBasis r j).2
    (k.residueBasis r).2 (k.shiftAt r j) clear

abbrev charge (clear : k.Clear r j) := (k.ground r j clear).space.1
abbrev storage (clear : k.Clear r j) := (k.ground r j clear).ambient.1

theorem ground_size (clear : k.Clear r j) : (k.ground r j clear).space.1 ≤ k.t :=
  ((k.sectionAt r j).setup_space (k.baseBasis r j).2 (k.layerBasis r j).2
    (k.residueBasis r).2 (k.shiftAt r j) clear).trans_le (k.layer_limit r j)

theorem ground_room (clear : k.Clear r j) : (k.ground r j clear).ambient.1 ≤ k.t ^ 4 :=
  ((k.sectionAt r j).setup_matrix (k.baseBasis r j).2 (k.layerBasis r j).2
    (k.residueBasis r).2 (k.shiftAt r j) clear).trans_le (k.matrix_limit r j)

end Equation

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open HistoryRAM.LinearizationRAMLayer LinearizationRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented
attribute [local instance] GI.Auxiliary.Projection.Common.finite

variable {w : Site} (t : w.Prepared) (r : t.Ready) (j : ℕ)

abbrev layerGround (clear : t.equation.Clear r j) := t.equation.ground r j clear

theorem layer_small (clear : t.equation.Clear r j) :
    t.equation.charge r j clear < w.j.dimension :=
  (t.equation.ground_size r j clear).trans_lt t.strict

theorem layer_room (clear : t.equation.Clear r j) :
    t.equation.storage r j clear ≤ w.j.dimension^4 :=
  (t.equation.ground_room r j clear).trans (Nat.pow_le_pow_left t.strict.le _)

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
