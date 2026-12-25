module

public import Isomorphism.LogSquared.LightRAM.Native

@[expose] public section

/-! # Write the full prime-field matrix of any requested projective operator -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}
open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

namespace Visible

variable (h : Visible aux Γ x)
include h

theorem liftFin (n : α → ℕ) : Visible aux (Γ.bindFin n) (x ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem move (g : ∀ i, (x i).N.A.ambient)
    (hg : Scan.Table Γ (fun i => (x i).amb (g i)))
    (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).vector (v i))) :
    Word Γ (fun i => (x i).vector ((x i).N.D.action.act (g i) (v i))) :=
  h.act (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ g v hg hv

variable [∀ i, Module (ZMod (x i).B.p) (x i).N.V]
    [∀ i, IsScalarTower (ZMod (x i).B.p) (x i).B.F (x i).N.V]

theorem forward (g : ∀ i, (x i).N.A.ambient)
    (hg : Scan.Table Γ (fun i => (x i).amb (g i))) :
    let a := fun i => Coordinates.fromBasis (tower (x i).B.e (x i).N.b)
    Word Γ (fun i => Elimination.rows (a i).tests
      ((a i).gens.map ((x i).N.D.action.act (g i)))) := by
  let c := fun i => tower (x i).B.e (x i).N.b
  let a := fun i => Coordinates.fromBasis (c i)
  let m := fun i => (a i).gens.length
  have rows := Nonunit.basis_rows c h.field.prime (h.data.n.mul h.field.size)
  have width := Nonunit.basis_width c (h.data.n.mul h.field.size)
  have v := Elimination.all_rows (p := fun i => (x i).B.p) (V := fun i => (x i).N.V)
    (cs := fun i => (a i).tests) (xs := fun i => (a i).gens) width rows
  have z := (h.liftFin m).move (fun z => g z.1) (hg.liftFin m)
    (fun z => (a z.1).gens.get z.2)
    (v.congr fun z => (native_row (x z.1).B.e (x z.1).N.b _).symm)
  exact Elimination.map_rows (p := fun i => (x i).B.p) (V := fun i => (x i).N.V)
    (cs := fun i => (a i).tests) (l := fun i => (a i).gens)
    (fun i => ⇑((x i).N.D.action.act (g i))) (Elimination.count rows)
    (z.congr fun i => native_row (x i.1).B.e (x i.1).N.b _)

end Visible

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
