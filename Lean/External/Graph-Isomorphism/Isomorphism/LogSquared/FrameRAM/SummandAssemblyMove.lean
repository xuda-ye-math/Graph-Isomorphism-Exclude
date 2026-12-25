module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblySingle

@[expose] public section

/-! # Convert a variable family of regular translations to one permutation table -/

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
namespace Indexed
open Slot.FiniteTable

theorem change {X : α → Type} [∀ i, Group (X i)]
    (l : ∀ i, CoverTable (X i)) (x : ∀ i, X i)
    (w : Rule Γ l) (r : Num Γ (fun i => Roster.rank (l i) (x i))) :
    Num (Γ.bindFin (span l))
      (fun z => Roster.rank (l z.1) (item l z * (x z.1)⁻¹)) := by
  let inc : Inclusion Γ (Γ.bindFin (span l)) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have k : Rule (Γ.bindFin (span l)) (fun z => l z.1) := by
    refine ⟨w.length.liftFin _,?_⟩
    intro β Δ e f
    exact w.law (e := Sigma.fst ∘ e) ⟨f.port ∘ inc.port,fun i z =>
      (f.value (inc.port i) z).trans (inc.value i (e z))⟩
  exact k.translate (item l) (fun z => x z.1) (entries l) (r.liftFin _)

theorem onTail {n : α → ℕ} {g : ∀ i, Perm (n i)}
    (h : Scan.Table Γ g) :
    Num (Γ.bindFin fun i => (natural (n i)).rows.length)
      (fun z => Roster.rank (natural (n z.1)) (g z.1 ((natural (n z.1)).rows.get z.2))) := by
  let m := fun i => (natural (n i)).rows.length
  have r : Num (Γ.bindFin m) (fun z => ((natural (n z.1)).rows.get z.2).val) :=
    (Num.finIndex Γ m).congr fun z =>
      (Roster.rank_at (natural (n z.1)) z.2).symm.trans (natural_rank _)
  exact ((h.liftFin m).apply r).congr fun _ => (natural_rank _).symm

variable {I : α → Type} {T : ∀ i, I i → Type} [∀ i j, Group (T i j)]
    (s : ∀ i, CoverTable (I i)) (l : ∀ i j, CoverTable (T i j))

abbrev localTable (z : Σ i, Fin (s i).rows.length) := l z.1 ((s z.1).rows.get z.2)
abbrev Rules (Γ : Formula.Context α) :=
  Rule (Γ.bindFin fun i => (s i).rows.length) (localTable s l)

theorem neutral (w : Rules s l Γ) : Point s l Γ (fun _ _ => 1) := w.identity

abbrev order (n : α → ℕ) (i : α) : RegularOrder (T i) (Fin (n i)) :=
  ⟨s i,l i,natural (n i)⟩

theorem table {n : α → ℕ} (h : RegularOrder.Read Γ (order s l n)) (w : Rules s l Γ)
    (g : ∀ i, Full (T i) (Fin (n i))) (j : Point s l Γ (fun i => (g i).1))
    (f : Scan.Table Γ (fun i => (g i).2)) :
    Scan.Table Γ (fun i => (order s l n i).action (g i)) :=
  h.action g ⟨change (localTable s l) (fun z => (g z.1).1 ((s z.1).rows.get z.2)) w j,
    onTail f⟩

end Indexed
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
