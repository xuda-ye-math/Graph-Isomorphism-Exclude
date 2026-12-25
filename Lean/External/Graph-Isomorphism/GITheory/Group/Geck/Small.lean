module

public import GITheory.Group.Geck.Certificate

@[expose] public section

/-!
# Closed lists of root labels for the exceptional Cartan matrices

Starting with the simple rows, repeatedly subtract the appropriate
Cartan multiple until no new labels occur. The lists retain only the
nonnegative codes. The Lean kernel independently checks containment
of all simple rows and closure under every simple reflection.
-/

namespace GI.Geck.Code

private def g2Labels : List ℕ :=
  [1, 7, 8, 15, 22, 23]

theorem g2 : Certified (CartanMatrix.G₂) 12 := by
  refine ⟨g2Labels,by decide,?_⟩
  decide +kernel

private def d4Labels : List ℕ :=
  [6, 8, 120, 441, 447, 449, 455, 561, 567, 569,
   575, 1016]

theorem d4 : Certified (CartanMatrix.D 4) 24 := by
  refine ⟨d4Labels,by decide,?_⟩
  decide +kernel

private def f4Labels : List ℕ :=
  [1, 6, 7, 56, 57, 63, 113, 119, 120, 392,
   448, 449, 455, 505, 511, 512, 568, 897, 903, 904,
   960, 1016, 1017, 1023]

theorem f4 : Certified (CartanMatrix.F₄) 48 := by
  refine ⟨f4Labels,by decide,?_⟩
  decide +kernel

end GI.Geck.Code
