module

public import Isomorphism.LogSquared.AlphabetRAM.FixedMap
public import Isomorphism.LogSquared.AlphabetRAM.Small

@[expose] public section

/-! # Choosing the natural domain from degree seven onward -/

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


open GI.Simple Fixed
namespace Seven

theorem alternatives : NaturalAlternating c.denote ↔
    large c.denote ∨ matchesAlt c 7 ∨ matchesAlt c 8 := by
  constructor
  · rintro ⟨j,h,e⟩
    rcases (show 9 ≤ j ∨ j = 7 ∨ j = 8 by omega) with hj|rfl|rfl
    · exact Or.inl ⟨j,hj,e⟩
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  rintro (⟨j,h,e⟩|h|h)
  · exact ⟨j,by omega,e⟩
  · exact ⟨7,le_rfl,h⟩
  exact ⟨8,by decide,h⟩

theorem eight (s : NaturalAlternating c.denote)
    (h : ¬ large c.denote) (k : ¬ matchesAlt c 7) : matchesAlt c 8 :=
  (((alternatives c).mp s).resolve_left h).resolve_left k

def chosen (s : NaturalAlternating c.denote) : NaturalModel c.denote :=
  if h : large c.denote then lettering c h
  else if k : matchesAlt c 7 then atDegree c le_rfl k
  else atDegree c (by decide : 7 ≤ 8) (eight c s h k)

theorem bounded (s : NaturalAlternating c.denote) {t : ℕ} (e : EmbedsSym t c.denote) :
    7 ≤ (chosen c s).count ∧ (chosen c s).count ≤ t :=
  ⟨(chosen c s).seven,alt_degree_le ((by decide : 3 ≤ 7).trans (chosen c s).seven)
    (chosen c s).ident e⟩

variable {c} {d : Cover (Fin k)} (a : Arrow c d) (s : NaturalAlternating c.denote)

include a in
theorem target (s : NaturalAlternating c.denote) : NaturalAlternating d.denote := by
  obtain ⟨j,h,⟨f⟩⟩ := s
  exact ⟨j,h,⟨a.iso.symm.trans f⟩⟩

include a in
theorem notLarge (h : ¬ large c.denote) : ¬ large d.denote := by
  rintro ⟨j,hj,⟨f⟩⟩
  exact h ⟨j,hj,⟨a.iso.trans f⟩⟩

abbrev transport := (chosen c s).induced (chosen d (target a s)) a.iso

theorem pickLarge (h : large c.denote) : chosen c s = lettering c h := by
  rw [chosen, dite_eq_left h]

theorem pickSeven (h : ¬ large c.denote) (k : matchesAlt c 7) :
    chosen c s = atDegree c le_rfl k := by
  rw [chosen, dite_eq_right h, dite_eq_left k]

theorem pickEight (h : ¬ large c.denote) (k : ¬ matchesAlt c 7) :
    chosen c s = atDegree c (by decide : 7 ≤ 8) (eight c s h k) := by
  rw [chosen, dite_eq_right h, dite_eq_right k]

theorem large_eq (h : large c.denote) :
    table (transport a s) = table (a.move h) := by
  rw [transport,pickLarge s h,pickLarge _ (a.right h)]

theorem seven_eq (h : ¬ large c.denote) (k : matchesAlt c 7) :
    table (transport a s) = table (Fixed.move le_rfl a k) := by
  rw [transport,pickSeven s h k,pickSeven _ (notLarge a h) (Fixed.across a k)]
  rfl

theorem eight_eq (h : ¬ large c.denote) (k : ¬ matchesAlt c 7) :
    table (transport a s) = table (Fixed.move (by decide : 7 ≤ 8) a (eight c s h k)) := by
  have k' : ¬ matchesAlt d 7 := fun t => k ⟨a.iso.trans t.some⟩
  rw [transport,pickEight s h k,pickEight _ (notLarge a h) k']
  rfl

end Seven

end GI.LogSquared.Alphabet
end
