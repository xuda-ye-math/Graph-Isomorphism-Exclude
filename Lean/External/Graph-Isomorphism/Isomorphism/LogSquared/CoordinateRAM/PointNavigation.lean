module

public import Isomorphism.LogSquared.CoordinateRAM.PointCertified
public import Isomorphism.LogSquared.CoordinateRAM.PointRoute

@[expose] public section

/-! # Read both outputs of the same block scan without unfolding the native input -/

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

open GI.RAM.First.Quartic.OrbitScan GI.RAM.Quartic


open GI.Vector.Coordinates.Decompose.Effective

theorem navigate {m : α → ℕ} {G X : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {u : ∀ i, G i →* Perm (m i)} {π : ∀ i, G i →* Equiv.Perm (X i)}
    {a : ∀ i, X i} {xs : ∀ i, List (X i)}
    (D : ∀ i, SlotOrbit (π i)) (s : ∀ i, List (G i)) (mk : ∀ i, Ordered (D i) (s i) (xs i))
    (mv : Moves Γ u π xs a) (ord : ∀ i, Listing (xs i))
    (hm : Num Γ m) (hn : Num Γ (fun i => (xs i).length))
    (p : PermList Γ (fun i => (s i).map (u i))) :
    Spectral.At Γ xs (fun i => (D i).embed ((D i).kind (a i))) ∧
    Scan.Table Γ (fun i => u i ((D i).transport (a i))) := by
  have ha := anchor mv ord hm hn s p
  have ht := GI.RAM.First.Quartic.OrbitScan.transport mv ord hm hn s p
  have eq := fun i => mk i inferInstance inferInstance (a i)
  constructor
  · obtain ⟨j,hj,ej⟩ := ha
    exact ⟨j,hj,fun i => (ej i).trans (eq i).1.symm⟩
  · apply Word.congr ht
    intro i
    exact congrArg (fun g => (Codec.permutation (m i)).put (u i g)) (eq i).2.symm

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
