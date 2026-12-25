module

public import Isomorphism.LogSquared.LeafRAM.SlotAccess
public import Isomorphism.LogSquared.CoordinateRAM.PointActionApply

@[expose] public section

/-! # Writing a restricted linear map without an extension-field lookup table

The evaluator reads an entry of the extension-field matrix at a time. Apply
it to the prime-field basis vectors, then pack the resulting list in the
same order as the coordinates for endomorphisms.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open GI.FiniteAlgebra.ExtensionRows GI.RAM.Quartic.Elimination Module

namespace LetterRead
variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K V : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    [∀ i, FiniteDimensional (ZMod (p i)) (V i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (c : ∀ i, Basis (Fin (n i)) (K i) (V i)) (T : ∀ i, V i →ₗ[K i] V i)

theorem pack (h : Nonunit.Visible Γ b) (hn : Num Γ n)
    (a : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ r : ∀ i, Fin (n (e i)), Num Δ (fun i => (r i).val) →
      ∀ s : ∀ i, Fin (n (e i)), Num Δ (fun i => (s i).val) →
      Word Δ (fun i => row (Coordinates.fromBasis (b (e i))).tests
        ((c (e i)).repr (T (e i) (c (e i) (s i))) (r i)))) :
    Word Γ (fun i => row (Coordinates.fromBasis (tower (b i) (c i))).endomorphisms.tests
      ((T i).restrictScalars (ZMod (p i)))) := by
  let B := fun i => tower (b i) (c i)
  let D := fun i => Coordinates.fromBasis (B i)
  let l := fun i => (D i).gens
  let m := fun i => (l i).length
  have width := Nonunit.basis_width B (hn.mul h.size)
  have w := Nonunit.basis_rows B h.prime (hn.mul h.size)
  apply Operators.Full.pack D (fun i => (T i).restrictScalars (ZMod (p i))) width
  apply map_rows (l := l) (cs := fun i => (D i).tests)
    (fun i => (T i).restrictScalars (ZMod (p i))) (count w)
  apply TensorEntry.applyMap (fun z : Σ i, Fin (m i) => c z.1)
    (fun z => c z.1) (fun z => T z.1) (h.liftFin m) (hn.liftFin m) (hn.liftFin m)
    _ (fun z => (l z.1).get z.2) (all_rows width w)
  intro β Δ e inc
  exact a (e := fun i => (e i).1) ⟨fun j => inc.port (some j),fun j z => inc.value (some j) z⟩

end LetterRead

end GI.LogSquared.Wide.Wire.LeafPlay
end
