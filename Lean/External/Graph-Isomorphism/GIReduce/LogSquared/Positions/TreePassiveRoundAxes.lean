module

public import GIReduce.LogSquared.Positions.TreePassiveRoundAnswer

@[expose] public section

/-!
# Retain a simultaneous simple quotient on exactly the new positions
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {G Q I : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    (ι : I → Index P) (hi : Injective ι)

def selectedAxes : layer q P →* ∀ i, simpleType P (ι i) :=
  MonoidHom.pi fun i => (Pi.evalMonoidHom (simpleType P) (ι i)).comp (axes q P)

include hi hq in
theorem selectedAxes_onto : Surjective (selectedAxes q P ι) := by
  classical
  intro y
  let f (a : Index P) : simpleType P a :=
    if h : ∃ i, ι i = a then h.choose_spec ▸ y h.choose else 1
  obtain ⟨g,hg⟩ := axes_onto q hq P f
  refine ⟨g,funext fun i => ?_⟩
  change axes q P g (ι i) = _
  rw [hg]
  have h : ∃ k, ι k = ι i := ⟨i,rfl⟩
  simp only [f,dite_eq_left h]
  have aux (k : I) (hk : ι k = ι i) : hk ▸ y k = y i := by
    have he := hi hk
    subst k
    rfl
  exact aux h.choose h.choose_spec

end Passive

end Mixed
end GI.LogSquared.Positions
end

