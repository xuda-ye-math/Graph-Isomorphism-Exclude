module

public import Isomorphism.Quartic.Affine.Principal.Ending
public import GIReduce.Vector.Affine.Induced.Quartic.Finish

@[expose] public section

/-!
# Ordered principal completion with a specified local image solver
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open GI.Vector.Affine

def ending (A : Frame.Images) (E : Short.Engine) (a i : ℕ) : Principal.Ending a i where
  finish _ C v w hs := A.finish C v w E hs

theorem ending_priced (A : Frame.Images) (E : Short.Engine) (a i : ℕ)
    {c : ℕ} (hc : E.algorithm.Priced c) :
    (ending A E a i).Priced (Frame.Images.exponent a i c) := by
  intro p d N _ P _ _ M h C v w hs
  exact A.priced v w E hs hc h C

end GI.RAM.First.Quartic.Inflation.Affine.Induced
