module

public import Isomorphism.LogSquared.MinimalRAM.Eliminate
public import Isomorphism.LogSquared.QuotientRAM.Values

@[expose] public section

/-! # All adjusted generators and all denominator generators -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



namespace Row
variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}

theorem transformed (p : ∀ i, Piece (z i)) (h : Piece.Given p Γ)
    (s : ∀ i, List (z i).group)
    (hs : PermList Γ (fun i => (s i).map (z i).group.subtype)) :
    PermList Γ (fun i => (corrected (p i) (s i)).map (z i).group.subtype) := by
  let k := fun i => (s i).length
  let r := fun i (x : (z i).group) =>
    (z i).group.subtype x * ((p i).action (collected (p i) x))⁻¹
  have hk : Num Γ k := hs.count.congr (fun _ => List.length_map _)
  have all := Atom.Probe.entries (l := s) (f := fun i => (z i).group.subtype) hs h.cover.degree
  have a := full_table (fun w : Σ i, Fin (k i) => p w.1) (Piece.liftFin p h k)
    (fun w => (s w.1).get w.2) all
  have deg := h.cover.degree.liftFin k
  have rows := Atom.Probe.mapTables (l := s) r hk (all.mul (a.inv deg) deg)
  apply Word.congr (rows.append h.cover.relations)
  intro i
  simp only [corrected,List.map_append,List.map_map]
  congr 2

end Row

end GI.LogSquared.MinimalRAM
end
