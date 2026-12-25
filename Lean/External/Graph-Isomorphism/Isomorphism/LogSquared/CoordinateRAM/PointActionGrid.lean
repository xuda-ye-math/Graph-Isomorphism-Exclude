module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionEmpty

@[expose] public section

/-! # Group the data of one projected action before instantiating dependent tensor products -/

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

structure Grid (F : Type) [Field F] where
  X : Type
  [finite : Fintype X]
  [dec : DecidableEq X]
  W : X → Type
  [add : ∀ x, AddCommGroup (W x)]
  [linear : ∀ x, Module F (W x)]
  H : Type
  [group : Group H]
  M : TensorMotion F W H
  g : H
  l : List X
  hl : Listing l
  cell : ∀ x, Σ n : ℕ, Basis (Fin n) F (W x)
  m : ℕ
  basis : Basis (Fin m) F (⨂[F] x, W x)

attribute [instance] Grid.finite Grid.dec Grid.add Grid.linear Grid.group

namespace Grid

variable {F : Type} [Field F] (z : Grid F)

abbrev space := ⨂[F] x, z.W x
abbrev width (x : z.X) := (z.cell x).1
abbrev active (x : z.X) := (z.cell x).2

def act (v : z.space) : z.space := z.M.operator z.g v

end Grid

def Inputs (z : ∀ i, Grid (K i)) (Γ : Formula.Context α)
    (b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)) : Prop :=
  Needed (fun i => (z i).active) (fun i => (z i).basis) (fun i => (z i).hl)
    (fun i => (z i).M) (fun i => (z i).g) Γ b

theorem useGrid (z : ∀ i, Grid (K i)) (h : Nonunit.Visible Γ b)
    (hm : Num Γ (fun i => (z i).m)) (hs : Num Γ (fun i => (z i).l.length))
    (c : Inputs z Γ b) (v : ∀ i, (z i).space)
    (hv : Word Γ (fun i => JobTape.restrictedRow (b i) (z i).basis (v i))) :
    Word Γ (fun i => JobTape.restrictedRow (b i) (z i).basis ((z i).act (v i))) :=
  execute (fun i => (z i).active) (fun i => (z i).basis) (fun i => (z i).hl)
    (fun i => (z i).M) (fun i => (z i).g) h hm hs c v hv

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
