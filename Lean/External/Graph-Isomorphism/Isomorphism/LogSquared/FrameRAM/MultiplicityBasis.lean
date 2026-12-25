module

public import Isomorphism.LogSquared.FrameRAM.MultiplicityProbes

@[expose] public section

/-! # Choose the multiplicity basis by eliminating the projected rows over the center -/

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

variable {p n : ℕ} [Fact p.Prime] {Z C : Type} [AddCommGroup Z] [AddCommGroup C]
    [Module (ZMod p) Z] [Module (ZMod p) C]

namespace Summand
variable (s : Summand p Z C) (b : Basis (Fin n) (ZMod p) Z)
    (K : Type) [Field K] [Algebra (ZMod p) K] [Module K C] [IsScalarTower (ZMod p) K C]

def ordered : Basis (Fin (finrank K C)) K C :=
  let d := ExtensionRows.basis K (s.probes b)
  d.reindex (finCongr (by rw [finrank_eq_card_basis d,Fintype.card_fin]))

theorem relabel {K : Type} [Field K] [Module K C] {m t : ℕ}
    (a : Basis (Fin m) K C) (e : m = t) :
    (Coordinates.fromBasis (a.reindex (finCongr e))).gens = (Coordinates.fromBasis a).gens := by
  subst t
  simp [Coordinates.fromBasis]

theorem ordered_gens :
    (Coordinates.fromBasis (s.ordered b K)).gens =
      (Coordinates.fromBasis (ExtensionRows.basis K (s.probes b))).gens :=
  relabel _ _

end Summand
end Multiplicity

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

theorem chart (m : BasisRAM.Map Γ b b (fun i => (s i).idempotent))
    (a : ScalarSpace Γ c (fun i => (s i).probes (b i))) :
    ScalarChart Γ c (fun i => (s i).probes (b i))
      (fun i => (s i).ordered (b i) (K i)) :=
  ⟨a,(a.basis (m.images.congr fun i => ((s i).images (b i)).symm)).congr fun i =>
    congrArg (Elimination.rows ((s i).probes (b i)).tests)
      ((s i).ordered_gens (b i) (K i)).symm⟩

end Multiplicity

end GI.LogSquared.FrameRAM
end
