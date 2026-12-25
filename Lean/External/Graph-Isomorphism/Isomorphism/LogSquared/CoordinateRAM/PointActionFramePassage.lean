module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFramePort

@[expose] public section

/-! # Read the scaled action from a based passage between slots -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.FrameScale
open GI.RAM.First.Quartic.Inflation.Affine
namespace FramePlay
variable {p k n l : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {d : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

def PortReady (Γ : Formula.Context α) (d : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (u : ∀ i, Port (K i) (n i)) :=
  Num Γ (fun i => (u i).m) ∧
    Conjugation (fun i => (u i).slot) (fun i => (u i).rep) (fun i => (u i).frame) Γ d

def StepReady (Γ : Formula.Context α) (d : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (v : ∀ i, Passage (K i) (l i) (n i)) :=
  Entries (fun i => (v i).source.rep) (fun i => (v i).target.rep) (fun i => (v i).step) Γ d

theorem readPassage (v : ∀ i, Passage (K i) (l i) (n i)) (h : Nonunit.Visible Γ d)
    (hs : PortReady Γ d (fun i => (v i).source))
    (ht : PortReady Γ d (fun i => (v i).target)) (hv : StepReady Γ d v)
    (r : ∀ i, Fin (l i)) (hr : Num Γ (fun i => (r i).val))
    (s : ∀ i, Fin (n i)) (hc : Num Γ (fun i => (s i).val)) :
    TensorPlay.Scalar Γ d (fun i => (v i).entry (r i) (s i)) :=
  scaledEntry (fun i => (v i).source.slot) (fun i => (v i).source.rep)
    (fun i => (v i).source.frame) (fun i => (v i).target.slot) (fun i => (v i).target.rep)
    (fun i => (v i).target.frame) (fun i => (v i).step) h hs.1 ht.1 hs.2 ht.2 hv r hr s hc

end FramePlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
