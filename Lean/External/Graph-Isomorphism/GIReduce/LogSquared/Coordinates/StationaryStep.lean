module

public import GIReduce.LogSquared.Coordinates.TransitionIndex

@[expose] public section

/-!
# Reading a local group element when its position stays fixed
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]


noncomputable section
namespace TransitionIndex

variable {H X J K : Type} [Group H] [Group K] {k : X → J} {A : J → Type} [∀ j, Group (A j)]
    (D : Transitions H k A) (U : ∀ j, Subgroup (A j))
    (f : K →* H) (x : X) (fixed : ∀ g, D.π (f g) x = x)
    (inside : ∀ g, D.step (k x) (f g) x rfl ∈ U (k x))

theorem same (g : H) (y : X) (e : y = x) (h : k y = k x) :
    D.step (k x) g y h = D.step (k x) g x rfl := by subst y; rfl

def stationary : K →* U (k x) where
  toFun g := ⟨_,inside g⟩
  map_one' := Subtype.ext (by
    change D.step _ (f 1) x rfl = 1
    rw [map_one,one])
  map_mul' g h := Subtype.ext (by
    change D.step _ (f (g*h)) x rfl = D.step _ (f g) x rfl * D.step _ (f h) x rfl
    rw [map_mul,D.mul,same D x _ _ (fixed h)])

end TransitionIndex
end
end GI.LogSquared.Coordinates

