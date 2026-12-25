module

public import Isomorphism.LogSquared.MinimalRAM.Component
public import Isomorphism.LogSquared.MinimalRAM.Fold

@[expose] public section

/-! # A polynomial routine for an entire nonabelian chief factor -/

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

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {z : ∀ i, Cover (Fin (n i))} (p : ∀ i, Piece (z i))
    (h : Piece.Given p Γ) (x : ∀ i, (z i).group)
    (hx : Scan.Table Γ (fun i => (z i).group.subtype (x i)))
include h hx

theorem full_table :
    Scan.Table Γ (fun i => (p i).action (collected (p i) (x i))) := by
  let l := fun i => (p i).representatives
  let k := fun i => (l i).length
  obtain ⟨_,_,r⟩ := Piece.seed_and_orbit p h
  have count : Num Γ k := r.count.congr (fun _ => List.length_map _)
  have entries := Atom.Probe.entries (l := l) (f := fun i => (z i).group.subtype)
    r h.cover.degree
  have extra : Piece.Given (fun a : Σ i, Fin (k i) => p a.1) (Γ.bindFin k) :=
    ⟨⟨h.cover.degree.liftFin k,h.cover.gens.liftFin k,h.cover.relations.liftFin k⟩,
      h.upper.liftFin k⟩
  have tab := single_table _ extra (fun a => x a.1) (hx.liftFin k)
    (fun a => (l a.1).get a.2) entries
  apply Word.congr (multiply l (fun i => (p i).action ∘ single (p i) (x i))
    h.cover.degree count tab)
  intro i
  simp only [collected,l,map_list_prod,List.map_map]

end Row

end GI.LogSquared.MinimalRAM
end
