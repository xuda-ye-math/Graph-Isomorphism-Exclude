module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyAction
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyOrder
public import GIMachine.First.Atom.Pointwise.Columns

@[expose] public section

/-! # Place two faithful actions in disjoint intervals of one table -/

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
theorem combine {n m : α → ℕ} {x : ∀ i, Perm (n i)} {y : ∀ i, Perm (m i)}
    (hn : Num Γ n) (hm : Num Γ m) (hx : Scan.Table Γ x) (hy : Scan.Table Γ y) :
    Scan.Table Γ (fun i => First.Lift.block (n i) (m i) (x i,y i)) :=
  Atom.Pointwise.join_table hn hm hx hy (fun _ => First.Lift.left _)
    (fun _ => First.Lift.right _)

theorem unit {n : α → ℕ} (hn : Num Γ n) : Scan.Table Γ (fun i => (1 : Perm (n i))) :=
  Scan.table hn (Num.finIndex Γ n)

theorem neutralImage {G : α → Type} [∀ i, Group (G i)] {n : α → ℕ}
    (f : ∀ i, G i →* Perm (n i)) (hn : Num Γ n) :
    Scan.Table Γ (fun i => f i 1) :=
  Word.congr (unit hn) fun i => congrArg (Codec.permutation (n i)).put (map_one (f i)).symm

namespace Read
variable {a : α → Assembly} (h : Read Γ a)
include h

theorem degreeTotal : Num Γ (fun i => (a i).degree) := h.degree.add h.order.degree

theorem join (x : ∀ i, (a i).s.group) (y : ∀ i, (a i).G)
    (hx : Scan.Table Γ (fun i => (a i).s.act (x i)))
    (hy : Scan.Table Γ (fun i => (a i).regular (y i))) :
    Scan.Table Γ (fun i => (a i).joined (x i,y i)) :=
  combine h.degree h.order.degree hx hy

theorem drop (v : ∀ i, (a i).s.group)
    (hv : Scan.Table Γ (fun i => (a i).s.act (v i))) :
    Scan.Table Γ (fun i => (a i).joined (v i,1)) :=
  h.join v (fun _ => 1) hv (neutralImage (fun i => (a i).regular) h.order.degree)

end Read
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
