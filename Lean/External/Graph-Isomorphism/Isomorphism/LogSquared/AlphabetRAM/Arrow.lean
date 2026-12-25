module

public import Isomorphism.LogSquared.AlphabetRAM.Visible

@[expose] public section

/-! # The letter map of a specified isomorphism given only on generators -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.Alphabet
open GI.LogSquared.QuotientChief
open GI.LogSquared.Wide.Wire.CoordinatePlay (large)
open GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m k : ℕ} (c : Cover (Fin m))


variable (d : Cover (Fin k))

structure Arrow where
  F : Morphism c d
  bijective : Function.Bijective F.map

namespace Arrow

variable {c d} (u : Arrow c d)

def iso := MulEquiv.ofBijective u.F.map u.bijective

include u in
theorem right (h : large c.denote) : large d.denote := by
  obtain ⟨i,hi,⟨e⟩⟩ := h
  exact ⟨i,hi,⟨u.iso.symm.trans e⟩⟩

abbrev move (h : large c.denote) :=
  (lettering c h).induced (lettering d (u.right h)) u.iso

end Arrow

variable {α β : Type} {Γ : Context α} {Δ : Context β} {n q : α → ℕ}
    {u : ∀ i, Cover (Fin (n i))} {v : ∀ i, Cover (Fin (q i))}

variable (a : ∀ i, Arrow (u i) (v i))
    (h : Word Γ (fun i => (a i).F.input)) (s : ∀ i, large (u i).denote)

include h

theorem across : Letters.Across Γ (fun i => chart (u i) (s i))
    (fun i => chart (v i) ((a i).right (s i))) (fun i => (a i).F.forward) := by
  intro δ E e r hr g hg
  have data := Morphism.parse (fun i => (a (e i)).F) (Word.pull h e r hr)
  have input : Scan.Table E (fun i => (u (e i)).group.subtype (g i)) := by
    apply Word.congr hg
    intro i
    simp only [act_eq]
    rfl
  apply Word.congr (Morphism.evaluate _ data g input)
  intro i
  simp only [act_eq]
  rfl

theorem letter (x : ∀ i, Fin (degree (u i) (s i))) (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => ((a i).move (s i) (x i)).val) := by
  have data := Morphism.parse _ h
  have hs := ready data.source s
  have ht := ready data.target (fun i => (a i).right (s i))
  exact hs.image_across ht (fun i => (a i).iso) (fun i => (a i).move (s i))
    (fun i => (lettering (u i) (s i)).induced_eq _ (a i).iso)
    (fun i => (a i).F.forward) (fun i => (a i).F.maps)
    (across a h s) x hx

end GI.LogSquared.Alphabet
end
