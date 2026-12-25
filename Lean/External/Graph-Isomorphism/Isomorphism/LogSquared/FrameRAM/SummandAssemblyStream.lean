module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyEmit
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyColumns

@[expose] public section

/-! # Relabel a list by reading a single permutation at a time -/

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
theorem transform {X : α → Type} {n m : α → ℕ} (l : ∀ i, List (X i))
    (f : ∀ i, X i → Perm (n i)) (g : ∀ i, X i → Perm (m i)) (hn : Num Γ n)
    (hf : PermList Γ (fun i => (l i).map (f i)))
    (read : ∀ (k : α → ℕ) (x : ∀ z : Σ i, Fin (k i), X z.1),
      Scan.Table (Γ.bindFin k) (fun z => f z.1 (x z)) →
      Scan.Table (Γ.bindFin k) (fun z => g z.1 (x z))) :
    PermList Γ (fun i => (l i).map (g i)) :=
  by
    have s := Atom.Probe.count (Γ := Γ) (l := l) (n := n) (f := f) hf
    have b := Atom.Probe.entries (Γ := Γ) (l := l) (n := n) (f := f) hf hn
    have w := read (fun i => (l i).length) (fun z => (l z.1).get z.2) b
    exact Atom.Probe.mapTables (Γ := Γ) (n := m) (l := l) g s w

namespace Read
variable {a : α → Assembly} (h : Read Γ a)
include h

theorem withTail (l : ∀ i, List (a i).s.π.ker)
    (v : PermList Γ (fun i => (l i).map (a i).radial)) :
    PermList Γ (fun i => (l i).map (a i).secondColumn) :=
  transform (X := fun i => ↥(a i).s.π.ker) (n := fun i => (a i).N)
    (m := fun i => (a i).degree) l (fun i => (a i).radial)
    (fun i => (a i).secondColumn) h.degree v (fun k x hx => (h.extend k).diagonal x hx)

end Read
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
