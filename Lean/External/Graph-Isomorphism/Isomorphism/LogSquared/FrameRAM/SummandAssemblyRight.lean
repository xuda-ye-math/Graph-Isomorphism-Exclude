module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyLeft

@[expose] public section

/-! # Read the new product action without assuming the forward map is injective -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
theorem suffix {n m : α → ℕ}
    {p : ∀ i, Perm (m i)} {q : ∀ i, Perm (n i + m i)}
    (hn : Num Γ n) (hm : Num Γ m) (h : Scan.Table Γ q)
    (e : ∀ i j, q i (Fin.natAdd (n i) j) = Fin.natAdd (n i) (p i j)) :
    Scan.Table Γ p := by
  have k := (h.liftFin m).apply (j := fun z => Fin.natAdd (n z.1) z.2)
    ((hn.liftFin m).add (Num.finIndex Γ m))
  apply Scan.table hm
  apply (k.sub (hn.liftFin m)).congr
  intro z
  simp only [e,Fin.val_natAdd,Nat.add_sub_cancel_left]

namespace Read
variable {a : α → Assembly} (h : Read Γ a)
include h

theorem earlier (g : ∀ i, (a i).B)
    (w : Scan.Table Γ (fun i => (a i).act (g i))) :
    Scan.Table Γ (fun i => (a i).earlier (g i)) :=
  Atom.Pointwise.left_table (n := fun i => (a i).N) (m := fun i => (a i).order.degree)
    h.degree w (fun i => (a i).left (g i))

theorem later (g : ∀ i, (a i).B)
    (w : Scan.Table Γ (fun i => (a i).act (g i))) :
    Scan.Table Γ (fun i => (a i).later (g i)) :=
  suffix (n := fun i => (a i).N) (m := fun i => (a i).order.degree)
    h.degree h.order.degree w (fun i => (a i).right (g i))

theorem images (l : ∀ i, List (a i).B)
    (v : PermList Γ (fun i => (l i).map (a i).act)) :
    PermList Γ (fun i => (l i).map (a i).later) :=
  transform (X := fun i => ↥(a i).B) (n := fun i => (a i).degree)
    (m := fun i => (a i).order.degree) l (fun i => (a i).act)
    (fun i => (a i).later) h.degreeTotal v (fun k x hx => (h.extend k).later x hx)

end Read
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
