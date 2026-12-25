module

public import Isomorphism.LogSquared.QuotientRAM.Factors
public import GIMachine.First.Image.Operations

@[expose] public section

/-! # Reading the seed and its whole conjugacy orbit -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

open GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Affine.Chart

namespace Piece

variable {c} (P : Piece c)

def request :=
  Codec.nat.put m ++ ((Codec.permutation m).list.put (c.generators.map c.group.subtype) ++
    ((Codec.permutation m).list.put (c.relations.map c.group.subtype) ++
      (Codec.permutation m).list.put (P.gens.map c.group.subtype)))

abbrev action : P.group →* Perm m := c.group.subtype.comp P.group.subtype

variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}
    (p : ∀ i, Piece (z i))

structure Given (Γ : Context α) : Prop where
  cover : Explicit.Wire.Given Γ z
  upper : PermList Γ (fun i => (p i).gens.map (act (z i)))

theorem given (h : Word Γ (fun i => (p i).request)) : Given p Γ := by
  unfold request at h
  obtain ⟨d,s⟩ := readNat h
  obtain ⟨g,r⟩ := Explicit.Wire.readList s
  obtain ⟨b,u⟩ := Explicit.Wire.readList r
  exact ⟨⟨d,g,b⟩,u⟩

theorem reduced (h : Explicit.Wire.Given Γ z) (l : ∀ i, List (z i).group)
    (hl : PermList Γ (fun i => (l i).map (act (z i)))) :
    PermList Γ (fun i => ((frame (z i)).domain.reduce (l i)).map (act (z i))) := by
  let w := fun i => Nonprincipal.searchView (view (z i))
  have hr : PermList Γ (fun i => (l i).map (w i).act) := by
    apply Word.congr hl
    intro i
    simp only [w,Nonprincipal.search_act]
  apply Word.congr (Atom.Pointwise.reduced w l h.degree hr)
  intro i
  simp only [w,Nonprincipal.search_act]

theorem seed_and_orbit (h : Given p Γ) :
    Scan.Table Γ (fun i => (p i).action (p i).job.seed.g) ∧
    PermList Γ (fun i => (p i).seedList.map (p i).action) ∧
    PermList Γ (fun i => (p i).representatives.map (act (z i))) := by
  let u := fun i => (p i).job
  have lower := base h.cover
  have upper := reduced h.cover (fun i => (p i).gens) h.upper
  have group := reduced h.cover (fun i => (z i).generators) h.cover.gens
  obtain ⟨root,hs⟩ := Seed.sectionSeed u h.cover.degree lower upper
  exact ⟨root,hs,Orbit.sectionReps u (fun i => (u i).seed) h.cover.degree root hs group⟩

end Piece

end GI.LogSquared.QuotientChief
end
