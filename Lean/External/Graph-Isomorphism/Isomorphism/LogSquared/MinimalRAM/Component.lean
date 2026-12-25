module

public import Isomorphism.LogSquared.MinimalRAM.Identify
public import Isomorphism.LogSquared.MinimalRAM.Data
public import Isomorphism.LogSquared.QuotientRAM.Actions

@[expose] public section

/-! # Reading one correction from ambient permutation tables -/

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

theorem single_table (g : ∀ i, (z i).group)
    (hg : Scan.Table Γ (fun i => (z i).group.subtype (g i))) :
    Scan.Table Γ (fun i => (p i).action (single (p i) (x i) (g i))) := by
  let d := fun i => part (p i) (g i)
  let f := fun i => step (p i) (x i)
  obtain ⟨_,seeds,_⟩ := Piece.seed_and_orbit p h
  have rows := Piece.conjugate p h (fun i => (p i).seedList) seeds g hg
  have rels := GI.RAM.First.Affine.Chart.Seed.relations (fun i => (p i).job)
    (QuotientChief.base h.cover)
  have proposed := Piece.conjugate p h _ rows x hx
  have giv : Read.Params d f Γ := ⟨h.cover.degree,rows,rels,proposed⟩
  exact Read.result d f (fun i => stable (p i) (x i) (g i)) giv

end Row

end GI.LogSquared.MinimalRAM
end
