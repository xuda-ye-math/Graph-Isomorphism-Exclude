module

public import GIReduce.Auxiliary.SingleExponential.Linearization.Aligned
public import Isomorphism.SingleExponential.Auxiliary.Linearization.Ground
public import Isomorphism.SingleExponential.Auxiliary.Layers.Faithful
public import Isomorphism.SingleExponential.Auxiliary.Refinement.Original

@[expose] public section

/-!
# Initial higher comparison on the original permutation labels

The identity witnesses used to align the target are unchanged by
passing to faithful labels. At every other label, use the two
prescribed choices to lift it into the original masks.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Linearization LinearizationRAM
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

section

variable {F M V G H K : Type} [Field F] [Ring M] [Algebra F M] [Finite M] [Ring V] [Algebra F V]
    [Group G] [Group H] [Group K] {P : Family F G M} {R : Family F H M}
    {z : Mˣ} {π : M →ₐ[F] V} (o : P.Origin R z π) (E B : Family F K M)
    (e : E.coeff = P.coeff) (b : B.coeff = R.coeff)

def changeLabel : E.Origin B z π where
  left := o.left
  right := o.right
  first := by
    rw [E.one_iff,e]
    exact (P.one_iff _).mp o.first
  second := by
    rw [B.one_iff,b]
    exact (R.one_iff _).mp o.second
  eq := o.eq

theorem target_change : (changeLabel o E B e b).target.val =
    o.right.val * z.val * (o.left⁻¹).val := rfl

end

namespace Equation

open LinearizationRAMLayer

variable (k : Equation) (r : k.Ready) (j : ℕ) (h : k.claim r (j+1))
    {G : Type} [Group G] (E B : Family k.F G r.1)
    (e : E.coeff = (k.leftFamily r).coeff)
    (b : B.coeff = (k.rightFamily r).coeff)

abbrev layerOrigin := changeLabel (k.originAt r j h) E B e b

theorem aligned : (k.adjusted r j h).u = (k.layerOrigin r j h E B e b).target :=
  Units.ext ((k.adjusted_value r j h).trans (target_change (k.originAt r j h) E B e b).symm)

variable (S : (k.stage r j).Lifts G)
    (valid : ∀ a g, E.allows a ((k.stage r j).P g) → B.allows a ((k.stage r j).B g) →
      S.valid a g)

def state (clear : k.Clear r j) :=
  S.aligned (E := E) (B := B) (z := k.targetUnit r) (k.sectionAt r j) (k.shiftAt r j)
    (@shifted k r j clear) (k.adjusted r j h) clear
    (k.baseBasis r j).2 (k.layerBasis r j).2 (k.residueBasis r).2
    (k.layerOrigin r j h E B e b) e b (k.aligned r j h E B e b) valid

end Equation

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open GI.Auxiliary.Common GI.Auxiliary.Common.Regular
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.Residue GI.Auxiliary.Radical GI.Auxiliary.SingleExponential.Linearization
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented
open LinearizationRAM GI.Auxiliary.SingleExponential.Refinement

variable {w : Site} (t : w.Prepared) (r : t.Ready) (j : ℕ) (h : t.equation.claim r (j+1))

theorem layer_valid (a : w.x.K) (g : (t.equation.stage r j).motions)
    (e : (t.firstOnLabels r).allows a ((t.equation.stage r j).P g))
    (b : (t.secondOnLabels r).allows a ((t.equation.stage r j).B g)) :
    (t.motion r j h).valid a g := by
  apply (t.matched_iff r j h (t.selected a) g).mpr
  rw [t.selected_label]
  exact ⟨e,b⟩

abbrev layerState (clear : t.equation.Clear r j) :=
  t.equation.state r j h (t.firstOnLabels r) (t.secondOnLabels r) rfl rfl
    (t.motion r j h) (t.layer_valid r j h) clear

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
