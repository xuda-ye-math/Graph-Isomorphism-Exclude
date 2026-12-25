module

public import GIReduce.Bound.LogSquared.OrbitCell.Properties
public import GIReduce.Bound.LogSquared.Equations.Quotient

@[expose] public section

/-!
# Transporting the actual module source through the marked action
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

set_option maxHeartbeats 1200000
theorem frame_short : (frame s O z hs hn).gens.length ≤ width s O z ^ 2 :=
  by
    unfold frame
    exact numbered_short s O z

theorem origin {n : ℕ} (h : Chief.FromCover N n) :
    Chief.FromCover (frame s O z hs hn) n := by
  obtain ⟨l,hl,H,⟨S⟩⟩ := h
  have ht : Chief.FromCover (w.orbitCover s O hs hn) n :=
    ⟨l,hl,H,⟨S.pull ((w.orbitSystem s).localLinear O) (w.OrbitStab s O).subtype
      ((w.orbitSystem s).window O).mkQ ((w.orbitSystem s).window O).mkQ_surjective
      (fun _ _ => rfl)⟩⟩
  obtain ⟨a,ha,B,⟨D⟩⟩ := Wide.Equations.inherits (through s O z hs hn O) ht
  exact ⟨a,ha,B,⟨D⟩⟩

end GI.LogSquared.Affine.Marker
end
