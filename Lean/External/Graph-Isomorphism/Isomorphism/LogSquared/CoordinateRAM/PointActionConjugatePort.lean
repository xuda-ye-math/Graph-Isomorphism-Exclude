module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionContractFrame

@[expose] public section

/-! # Match a based frame to the transporter of the underlying grid -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

open FramePlay GI.Vector.Coordinates.Decompose

variable {F : Type} [Field F] (z : Grid F) (x y : z.X)

def Grid.port (f : z.W x ≃ₗ[F] z.W y) : Port F (z.width x) where
  V := z.W x
  W := z.W y
  m := z.width y
  slot := z.active x
  rep := z.active y
  frame := f

def Grid.Realizes (T : z.space ≃ₗ[F] z.space) (v : Port F (z.width x)) : Prop :=
  ∃ f : z.W x ≃ₗ[F] z.W y, v = z.port x y f ∧
    ∀ A : End F (z.W x), T.symm.conj (slot F z.W x A) = slot F z.W y (f.conj A)

theorem portTable (Z : ∀ i, Grid (K i)) (T : ∀ i, (Z i).space ≃ₗ[K i] (Z i).space)
    (hn : ∀ i, (Z i).m ≠ 0)
    (a : Bidirectional (fun i => (Z i).active) (fun i => (Z i).basis)
      (fun i => (Z i).hl) T Γ b)
    (x y : ∀ i, (Z i).X)
    (hx : Address (fun i => (Z i).hl) Γ x) (hy : Address (fun i => (Z i).hl) Γ y)
    (v : ∀ i, Port (K i) ((Z i).width (x i)))
    (hv : ∀ i, (Z i).Realizes (x i) (y i) (T i) (v i)) :
    Conjugation (fun i => (v i).slot) (fun i => (v i).rep) (fun i => (v i).frame) Γ b := by
  choose f he hf using hv
  rw [funext he]
  exact readConjugation (fun i => (Z i).active) (fun i => (Z i).basis)
    (fun i => (Z i).hl) T x y f hn a hx hy hf

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
