module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Visible
public import Isomorphism.SingleExponential.Auxiliary.Linearization.Ground

@[expose] public section

/-!
# Fixed comparison data from a stored record

The layer number and the record suffice to recover the full
matrix algebra, the charged subspace and its source element.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.LinearizationRAM

open Formula GI.Position.Batches GI.FiniteAlgebra Module GI.Auxiliary.Radical RefinementRAM
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

abbrev Fixed {α : Type} (Γ : Formula.Context α)
    {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {M : α → Type} [∀ i, Ring (M i)] [∀ i, Algebra (ZMod (p i)) (M i)]
    {L : ∀ i, Layer (ZMod (p i)) (M i)}
    (s : ∀ i, (L i).Section)
    (c : ∀ i, IndexedBasis (ZMod (p i)) (L i).base)
    (v : ∀ i, IndexedBasis (ZMod (p i)) (L i).V)
    (w : ∀ i, IndexedBasis (ZMod (p i)) (W (M i)))
    (y : ∀ i, (L i).V) (clear : ∀ i, IsSemisimpleRing (L i).base) :=
  Static Γ (fun i => (s i).setup (c i).2 (v i).2 (w i).2 (y i) (clear i))

namespace LayerView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {M : α → Type} [∀ i, Ring (M i)] [∀ i, Algebra (ZMod (p i)) (M i)]
    {L : ∀ i, Layer (ZMod (p i)) (M i)}
    {s : ∀ i, (L i).Section}
    (c : ∀ i, IndexedBasis (ZMod (p i)) (L i).base)
    (v : ∀ i, IndexedBasis (ZMod (p i)) (L i).V)
    (w : ∀ i, IndexedBasis (ZMod (p i)) (W (M i)))
    (h : LayerView Γ s (fun i => (c i).2) (fun i => (v i).2) (fun i => (w i).2))
include h

theorem fixed (y : ∀ i, (L i).V)
    (hy : Word Γ (fun i => BasisRAM.vector (V := (L i).V) (v i).2 (-(y i))))
    (clear : ∀ i, IsSemisimpleRing (L i).base) :
    Fixed Γ s c v w y clear :=
  LayerView.static h y hy clear

end LayerView

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.Auxiliary.SingleExponential.Linearization LinearizationRAM
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented
open RefinementRAM LinearizationRAMLayer

structure FixedGround {α : Type} (Γ : Formula.Context α) (k : α → Equation)
    (r : ∀ i, (k i).Ready) (j : α → ℕ) (clear : ∀ i, (k i).Clear (r i) (j i)) : Prop where
  fixed : LinearizationRAM.Fixed Γ (L := fun i => (k i).stage (r i) (j i))
      (fun i => (k i).sectionAt (r i) (j i))
      (fun i => (k i).baseBasis (r i) (j i))
      (fun i => (k i).layerBasis (r i) (j i))
      (fun i => (k i).residueBasis (r i))
      (fun i => (k i).shiftAt (r i) (j i)) clear

namespace RecordView

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {k : α → Equation} {r : ∀ i, (k i).Ready} (h : RecordView Γ k r)
include h

variable {j : α → ℕ} (hj : Num Γ j)
include hj

theorem layerStatic (clear : ∀ i, (k i).Clear (r i) (j i)) :
    FixedGround Γ k r j clear :=
  ⟨LayerView.fixed (fun i => (k i).baseBasis (r i) (j i))
    (fun i => (k i).layerBasis (r i) (j i)) (fun i => (k i).residueBasis (r i))
    (h.layerView hj) (fun i => (k i).shiftAt (r i) (j i))
    (h.negative hj) clear⟩

end RecordView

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
open RefinementRAM HistoryRAM.LinearizationRAMLayer

namespace AtRecord

variable {α : Type} {Γ : Formula.Context α} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Forest.Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}
    (h : AtRecord f Γ w d t r) {j : α → ℕ} (hj : Num Γ j)
include h hj

theorem layerStatic (clear : ∀ i, (t i).equation.Clear (r i) (j i)) :
    HistoryRAM.FixedGround Γ (fun i => (t i).equation) r j clear :=
  @HistoryRAM.RecordView.layerStatic α Γ (fun i => (t i).equation) r h.recordView j hj clear

end AtRecord

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
