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

private def e6Labels : List ℕ :=
  [8, 62, 385, 447, 496, 504, 3144, 3529, 3591, 3640,
   3648, 4025, 4033, 4087, 4095, 25088, 28232, 28617, 28679, 28728,
   28736, 29113, 29121, 29175, 29183, 32257, 32265, 32319, 32327, 32704,
   32712, 32761, 32823, 33208, 36352, 61440]

theorem e6 : Certified (CartanMatrix.E 6) 72 := by
  refine ⟨e6Labels,by decide,?_⟩
  decide +kernel

private def e7Labels : List ℕ :=
  [1, 62, 63, 385, 447, 448, 496, 3144, 3529, 3591,
   3592, 3640, 4025, 4087, 4088, 25088, 28232, 28617, 28679, 28680,
   28728, 29113, 29175, 29176, 32257, 32319, 32320, 32704, 32705, 32767,
   200704, 225792, 228936, 229321, 229383, 229384, 229432, 229817, 229879, 229880,
   232961, 233023, 233024, 233408, 233409, 233471, 258049, 258111, 258112, 258496,
   258497, 258559, 261640, 261641, 261703, 262088, 262136, 262137, 262199, 262584,
   265728, 290816, 491520]

theorem e7 : Certified (CartanMatrix.E 7) 126 := by
  refine ⟨e7Labels,by decide,?_⟩
  decide +kernel

end GI.Geck.Code
