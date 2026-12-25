module

public import Isomorphism.LogSquared.FrameRAM.GradeTicket

@[expose] public section

/-! # Read the actual layer input and lift its vectors for the next operation -/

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

variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A V : α → Type} [∀ i, Ring (A i)] [∀ i, AddCommGroup (V i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, Module (A i) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (A i) (V i)]
    {w : ∀ i, Window (p i) (A i) (V i)}

variable {G : α → Type} [∀ i, Group (G i)] [∀ i, FiniteDimensional (ZMod (p i)) (V i)]
    {U : ∀ i, Blocks.Sections.Cover (A i) (ZMod (p i)) (G i) (V i)} {y : ∀ i, V i}
    (t : ∀ i, (U i).Ticket (w i).x (y i))
    (h : Access Γ (fun i => (w i).atTicket (t i)))
include h

theorem inputShown : Shown Γ (fun i => (w i).inputBasis (t i)) := h.embed.source

theorem bandInside : Word Γ (fun i => matrix ((w i).inputBasis (t i)) ((w i).rowsAt (t i))) :=
  h.bandRows

theorem point (hx : Word Γ (fun i => vector (w i).base (w i).x)) :
    Word Γ (fun i => vector ((w i).inputBasis (t i)) (t i).input.point) :=
  h.lower (fun i => (w i).x) (fun i => (t i).input.point)
    (fun i => (w i).point_eq (t i)) hx

theorem target (hy : Word Γ (fun i =>
    vector (w i).base ((U i).act (t i).coset.rep⁻¹ (y i)))) :
    Word Γ (fun i => vector ((w i).inputBasis (t i)) (t i).input.target) :=
  h.lower (fun i => (U i).act (t i).coset.rep⁻¹ (y i)) (fun i => (t i).input.target)
    (fun i => (w i).target_eq (t i)) hy

theorem lift (v : ∀ i, (t i).input.W)
    (hv : Word Γ (fun i => vector ((w i).inputBasis (t i)) (v i))) :
    Word Γ (fun i => vector (w i).base ((w i).representative (t i) (v i))) :=
  h.raise v hv

theorem move (g : ∀ i, Tail.group (t i).coset) (v : ∀ i, (t i).input.W)
    (hv : Word Γ (fun i => vector (w i).base
      ((U i).act (g i).val ((w i).representative (t i) (v i))))) :
    Word Γ (fun i => vector ((w i).inputBasis (t i)) ((t i).input.action.act (g i) (v i))) :=
  h.lower _ (fun i => (t i).input.action.act (g i) (v i))
    (fun i => (w i).motion (t i) (g i) (v i)) hv

theorem multiply (g : ∀ i, A i) (v : ∀ i, (t i).input.W)
    (hv : Word Γ (fun i => vector (w i).base
      (g i • (w i).representative (t i) (v i)))) :
    Word Γ (fun i => vector ((w i).inputBasis (t i)) (g i • v i)) :=
  h.lower _ (fun i => g i • v i) (fun i => (w i).scalar (t i) (g i) (v i)) hv

end Powers.Window

end GI.LogSquared.FrameRAM
end
