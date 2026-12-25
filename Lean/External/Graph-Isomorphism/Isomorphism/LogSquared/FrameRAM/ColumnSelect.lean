module

public import Isomorphism.LogSquared.FrameRAM.ColumnImage

@[expose] public section

/-! # Select comparison vectors over the extension using the existing summand measurements -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM GI.RAM.Quartic.Elimination
namespace Multiplicity

variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {Z C : α → Type} [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (C i)]
    [∀ i, Module (ZMod (p i)) (Z i)] [∀ i, Module (ZMod (p i)) (C i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (C i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (Z i)}
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {s : ∀ i, Summand (p i) (Z i) (C i)}

namespace Visible
variable (h : Visible Γ b c s) (xs : ∀ i, List (Z i))
    (hw : Word Γ (fun i => matrix (b i) (xs i)))
include h hw

omit [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)] in
theorem projected : Word Γ (fun i => rows ((s i).probes (b i)).tests ((xs i).map (s i).pull)) := by
  let m := fun i => (xs i).length
  have e := h.projection.liftFin m
  have y := e.apply (fun z => (xs z.1).get z.2)
    (e.source.get (hw.liftFin m) Sigma.snd (Num.finIndex Γ m))
  apply (map_rows (p := p) (V := Z) (l := xs) (cs := fun i => (axes (b i)).tests)
    (fun i => (s i).idempotent) (Elimination.count hw) y).congr
  intro i
  rw [Summand.measuredList,List.map_map]
  rfl

theorem selected : Word Γ (fun i => rows ((s i).probes (b i)).tests
    (ExtensionRows.select (K i) ((xs i).map (s i).pull))) :=
  h.space.select (h.projected xs hw)

theorem selectedCount : Num Γ (fun i =>
    (ExtensionRows.select (K i) ((xs i).map (s i).pull)).length) :=
  Elimination.count (h.selected xs hw)

end Visible
end Multiplicity

end GI.LogSquared.FrameRAM
end
