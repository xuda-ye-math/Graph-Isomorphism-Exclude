module

public import Isomorphism.LogSquared.CoordinateRAM.PointBlockFacts

@[expose] public section

/-! # Read a product using the loop based at the destination representative -/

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
variable {m : α → ℕ} (u : ∀ i, (b i).z.N.G →* Perm (m i))
    (hm : Num Γ m)

variable (s : Selected Γ b) (nav : Navigates Γ b u) (fixed : Stationary Γ b u)
    (g : ∀ i, (b i).z.R.here (b i).z.c (b i).z.main (b i).z.O) (hg : Scan.Table Γ (fun i => u i (g i).val.val))
    (c d : ∀ i, (b i).board.Cell)
    (hc : PointBoard.Located Γ (fun i => (b i).board) c)
    (hd : PointBoard.Located Γ (fun i => (b i).board) d)
    (P : α → Prop) (rulesAt : ∀ i, (b i).rules (g i) (c i) (d i) (P i))

include hm s nav fixed hg hc hd

theorem fromBlock (q : ∀ i, (b i).BlockFacts (g i) (c i) (d i) (P i)) :
    Num Γ (fun i => bit (P i)) := by
  let x := fun i => (q i).x
  let y := fun i => (q i).y
  let t := fun i => (q i).t
  have tx := (nav x (by
    obtain ⟨a,ha,ea⟩ := (s.read (fun i => (c i).1) hc.site).slot
    exact ⟨a,ha,fun i => (ea i).trans (q i).ex⟩)).2
  have ty := nav y (by
    obtain ⟨f,hf,ef⟩ := (s.read (fun i => (d i).1) hd.site).slot
    exact ⟨f,hf,fun i => (ef i).trans (q i).ey⟩)
  have w := (tx.mul hg hm).mul (ty.2.inv hm) hm
  have ht' : Scan.Table Γ (fun i => u i (t i).val.val.val) := by
    apply Word.congr w
    intro i
    with_reducible_and_instances
      exact congrArg (Codec.permutation _).put
        ((b i).loopImage (u i) (x i) (y i) (g i) (t i) ((q i).ht))
  unfold Stationary at fixed
  with_reducible_and_instances
    have v := fixed (fun i => (b i).representative (y i)) ty.1 t ht' (fun i => (q i).k) (fun i => (q i).l)
      (hc.row.congr fun i => ((q i).hk).symm) (hd.row.congr fun i => ((q i).hl).symm)
    exact v.congr fun i => congrArg bit (propext (q i).check.symm)

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
