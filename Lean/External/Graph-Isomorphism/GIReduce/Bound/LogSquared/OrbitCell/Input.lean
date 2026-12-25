module

public import GIReduce.Bound.LogSquared.OrbitCell.Restore

@[expose] public section

/-!
# The numbered input and generator equality at the marked frame
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Marker
open GI.Vector.Affine GI.FiniteAlgebra Subgroup GI.Sift
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)
    (z : Marker w (w.orbitRep s O))
open GI.Faithful GI.FiniteAlgebra.Transport
variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

def input : Numbered d (width s O z) (frame s O z hs hn).G := by
  unfold frame
  exact numbered s O z

set_option maxHeartbeats 1000000 in
theorem input_length :
    (input s O z hs hn).gens.length = (frame s O z hs hn).gens.length := by
  dsimp only [input,frame,id]

end GI.LogSquared.Affine.Marker
end
