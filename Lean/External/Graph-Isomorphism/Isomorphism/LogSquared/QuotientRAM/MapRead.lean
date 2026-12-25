module

public import Isomorphism.LogSquared.QuotientRAM.Morphism

@[expose] public section

/-! # Reading and pairing the separately supplied generator images -/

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

namespace Morphism

variable {α : Type} {Γ : Context α} {n q : α → ℕ}
    {u : ∀ i, Cover (Fin (n i))} {v : ∀ i, Cover (Fin (q i))}
    (f : ∀ i, Morphism (u i) (v i))

structure Data (Γ : Context α) : Prop where
  source : Explicit.Wire.Given Γ u
  target : Explicit.Wire.Given Γ v
  images : PermList Γ (fun i => ((f i).pairs.map Prod.snd).map (v i).group.subtype)

theorem parse (h : Word Γ (fun i => (f i).input)) : Data f Γ := by
  simp only [input,QuotientChief.input,List.append_assoc] at h
  obtain ⟨x,y⟩ := readNat h
  obtain ⟨s,t⟩ := Explicit.Wire.readList y
  obtain ⟨a,b⟩ := Explicit.Wire.readList t
  obtain ⟨m,z⟩ := readNat b
  obtain ⟨p,q⟩ := Explicit.Wire.readList z
  obtain ⟨r,w⟩ := Explicit.Wire.readList q
  exact ⟨⟨x,s,a⟩,⟨m,p,r⟩,w⟩

theorem tables (s : ∀ i, List (u i).group)
    (hs : PermList Γ (fun i => (s i).map (u i).group.subtype)) :
    PermList Γ (fun i => (s i).map (view (u i)).act) := by
  apply Word.congr hs
  intro i
  simp only [action]
  rfl

theorem data (s : ∀ i, List (u i).group)
    (hs : PermList Γ (fun i => (s i).map (view (u i)).act)) :
    PermList Γ (fun i => (s i).map (u i).group.subtype) := by
  apply Word.congr hs
  intro i
  simp only [action]
  rfl

variable (h : Data f Γ)
include h

theorem aligned :
    PermList Γ (fun i => ((f i).pairs.map Prod.fst).map (view (u i)).act) := by
  apply tables
  apply Word.congr h.source.gens
  intro i
  simp only [(f i).first]

theorem paired :
    PermList Γ (fun i => (f i).pairs.map
      (Atom.General.Paired.view (view (u i)) (view (v i))).act) := by
  let l := fun i => (f i).pairs
  apply Pairing.join (fun i => view (u i)) (fun i => view (v i)) l
    (fun _ g => g.1) (fun _ g => g.2) h.source.degree h.target.degree
  · apply Word.congr (aligned f h)
    intro i
    exact congrArg (Codec.permutation (n i)).list.put
      (List.map_map (l := l i) (f := Prod.fst) (g := (view (u i)).act))
  · apply Word.congr (tables (fun i => (f i).pairs.map Prod.snd) h.images)
    intro i
    exact congrArg (Codec.permutation (q i)).list.put
      (List.map_map (l := l i) (f := Prod.snd) (g := (view (v i)).act))

end Morphism

end GI.LogSquared.QuotientChief
end
