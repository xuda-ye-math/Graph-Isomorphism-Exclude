module

public import Isomorphism.LogSquared.FrameRAM.GradeBand

@[expose] public section

/-! # Move between aligned layer vectors and representatives in the original module -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
namespace Powers.Window
open Blocks Blocks.Sections
variable {p : ℕ} [Fact p.Prime] {A V : Type} [Ring A] [AddCommGroup V]
    [Algebra (ZMod p) A] [Module (ZMod p) V] [Module A V] [IsScalarTower (ZMod p) A V]
    (w : Window p A V)

abbrev raise (v : w.ambient) : V := w.sectionMap v.val

theorem projected (v : w.ambient) : w.project (w.raise v) = v.val :=
  GI.Auxiliary.Radical.Space.right w.base w.lowRows w.low_span v.val

end Powers.Window

open GI.RAM.Auxiliary.SingleExponential BasisRAM
namespace Powers.Window
open Blocks Blocks.Sections

variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A V : α → Type} [∀ i, Ring (A i)] [∀ i, AddCommGroup (V i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, Module (A i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (A i) (V i)]
    {w : ∀ i, Window (p i) (A i) (V i)}

namespace Access
variable (h : Access Γ w)
include h

theorem lower (u : ∀ i, V i) (v : ∀ i, (w i).ambient)
    (e : ∀ i, (w i).project (u i) = (v i).val)
    (hu : Word Γ (fun i => vector (w i).base (u i))) :
    Word Γ (fun i => vector (w i).basis (v i)) :=
  h.embed.back (fun i => (w i).ambient.subtype_injective) v
    ((h.project.apply u hu).congr fun i => congrArg (vector (w i).quotient) (e i))

theorem raise (v : ∀ i, (w i).ambient)
    (hv : Word Γ (fun i => vector (w i).basis (v i))) :
    Word Γ (fun i => vector (w i).base ((w i).raise (v i))) :=
  h.sectionMap.apply _ (h.embed.apply v hv)

end Access
end Powers.Window

end GI.LogSquared.FrameRAM
end
