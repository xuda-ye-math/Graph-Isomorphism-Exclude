module

public import GITheory.Auxiliary.SingleExponential.Components.Side
public import GITheory.Auxiliary.SingleExponential.Components.Refresh

@[expose] public section

/-!
# Returning a side after recalibration

Changing the chosen lift preserves each physical pair separately.
The new family, target shift and coefficient basis are returned
unchanged. Only their comparison with the parent is transported.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {p r : G → Wˣ}
    (hp : ∀ g, P.allows g (p g)) (hr : ∀ g, R.allows g (r g))

theorem Pass.refresh {g : G} {a b : Wˣ} (h : Pass P R x y g a b) :
    Pass (P.refresh p hp) (R.refresh r hr) x y g a b :=
  ⟨(P.refresh_iff p hp _ _).mpr h.right,(R.refresh_iff r hr _ _).mpr h.left,h.eq⟩

def Side.unrefresh {s t s' t' : G → Wˣ → Prop}
    (a : Side (P.refresh p hp) s' t')
    (hs : ∀ g v, s g v → s' g v) (ht : ∀ g v, t g v → t' g v) :
    Side P s t where
  next := a.next
  lt := a.lt
  restrict g v h := (P.refresh_iff p hp _ _).mp (a.restrict g v h)
  shift := a.shift
  one := (P.refresh_iff p hp _ _).mp a.one
  source g v h := a.source g v (hs g v h)
  target g v h := a.target g v (ht g v h)

def undoRight (a : Right (P.refresh p hp) (R.refresh r hr) x y) : Right P R x y :=
  a.unrefresh hp (fun _ _ ⟨b,h⟩ => ⟨b,h.refresh hp hr⟩)
    (fun _ _ ⟨b,h⟩ => ⟨b,h.refresh hp hr⟩)

def undoLeft (a : Left (P.refresh p hp) (R.refresh r hr) x y) : Left P R x y :=
  a.unrefresh hr (fun _ _ ⟨b,h⟩ => ⟨b,h.refresh hp hr⟩)
    (fun _ _ ⟨b,h⟩ => ⟨b,h.refresh hp hr⟩)

end GI.Auxiliary.SingleExponential.Components
