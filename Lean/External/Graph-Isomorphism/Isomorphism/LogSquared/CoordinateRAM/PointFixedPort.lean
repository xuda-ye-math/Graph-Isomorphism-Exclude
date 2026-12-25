module

public import Isomorphism.LogSquared.CoordinateRAM.PointCellSource

@[expose] public section

/-! # Access contracts for a transported block and a stationary product -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


namespace Branch
variable {b : α → Branch}
open GI.RAM.Quartic
variable {m : α → ℕ}

abbrev travelBy (v : Branch) {d : ℕ} (f : v.z.N.G →* Perm d) (x : v.Block) :=
  f (v.D.transport x).val.val

def Navigates (Γ : Formula.Context α) (b : α → Branch)
    (u : ∀ i, (b i).z.N.G →* Perm (m i)) :=
  ∀ x : ∀ i, (b i).Block, Spectral.At Γ (fun i => (b i).z.slots)
    (fun i => (b i).origin (x i)) →
    Spectral.At Γ (fun i => (b i).z.slots)
      (fun i => (b i).origin ((b i).representative (x i))) ∧
    Scan.Table Γ (fun i => (b i).travelBy (u i) (x i))

abbrev fixing (v : Branch) (x : v.Block) := v.z.R.atBlock v.z.c v.z.main v.z.O x
abbrev rowsAt (v : Branch) (x : v.Block) := localValues v.z.R v.z.c v.z.main v.z.O x
abbrev fixedTest (v : Branch) (x : v.Block) (t : v.fixing x)
    (k l : Fin (v.rowsAt x).length) : Prop := by
  with_reducible_and_instances exact checks v.z.R v.z.c v.z.main v.z.O x t k l

def Stationary (Γ : Formula.Context α) (b : α → Branch)
    (u : ∀ i, (b i).z.N.G →* Perm (m i)) :=
  ∀ x : ∀ i, (b i).Block, Spectral.At Γ (fun i => (b i).z.slots)
    (fun i => (b i).origin (x i)) →
  ∀ t : ∀ i, (b i).fixing (x i), Scan.Table Γ (fun i => u i (t i).val.val.val) →
  ∀ k l : ∀ i, Fin ((b i).rowsAt (x i)).length,
    Num Γ (fun i => (k i).val) → Num Γ (fun i => (l i).val) →
    Num Γ (fun i => bit ((b i).fixedTest (x i) (t i) (k i) (l i)))

theorem loopImage (v : Branch) {d : ℕ} (f : v.z.N.G →* Perm d)
    (x y : v.Block) (g : v.z.R.here v.z.c v.z.main v.z.O) (t : v.fixing (v.representative y))
    (ht : t.val = v.D.transport x * g * (v.D.transport y)⁻¹) :
    v.travelBy f x * f g.val.val * (v.travelBy f y)⁻¹ = f t.val.val.val := by
  rw [ht]
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,travelBy]

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
