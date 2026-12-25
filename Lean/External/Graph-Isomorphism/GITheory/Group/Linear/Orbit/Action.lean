module

public import GITheory.Group.Linear.Orbit.Colors
public import GITheory.Group.Linear.Orbit.Primitive

@[expose] public section

/-!
# The permutation action on the orbit summands
-/

namespace GI.Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {H : Subgroup (V ≃ₗ[K] V)} {x y : V}

theorem orbit_move (g : H) (hy : y ∈ orbit H x) : g.val y ∈ orbit H x := by
  obtain ⟨a,rfl⟩ := hy
  exact ⟨g*a,rfl⟩

namespace Scan.Colors

variable (C : Colors H x)

def move (g : H) (i : Fin C.L.n) := C.L.number (g.val (C.L.rep i))

theorem move_number (g : H) (hy : y ∈ orbit H x) :
    C.move g (C.L.number y) = C.L.number (g.val y) :=
  C.stable g _ (C.L.mem _) y hy (C.L.right _)

theorem move_mul (g h : H) (i : Fin C.L.n) :
    C.move (g*h) i = C.move g (C.move h i) :=
  (C.move_number g (orbit_move h (C.L.mem i))).symm

theorem move_one (i : Fin C.L.n) : C.move 1 i = i := C.L.right i

def perm : H →* Equiv.Perm (Fin C.L.n) where
  toFun g := {
    toFun := C.move g
    invFun := C.move g⁻¹
    left_inv i := by rw [← C.move_mul,inv_mul_cancel,C.move_one]
    right_inv i := by rw [← C.move_mul,mul_inv_cancel,C.move_one] }
  map_one' := Equiv.ext C.move_one
  map_mul' g h := Equiv.ext (C.move_mul g h)

theorem nontrivial (hx : x ≠ 0) (i : Fin C.L.n) : Nontrivial (C.space i) := by
  have hm := C.contains (C.L.mem i)
  rw [C.L.right] at hm
  refine ⟨⟨_,hm⟩,0,?_⟩
  intro he
  have hz : C.L.rep i = 0 := congrArg Subtype.val he
  obtain ⟨g,hg⟩ := C.L.mem i
  exact hx (g.val.injective ((hg.trans hz).trans (map_zero g.val).symm))

theorem move_mem (g : H) (i : Fin C.L.n) (z : C.space i) :
    g.val z.val ∈ C.space (C.perm g i) := by
  have h : C.space i ≤ (C.space (C.perm g i)).comap g.val.toLinearMap := by
    apply Submodule.span_le.mpr
    intro b hb
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hb
    change g.val b ∈ C.space (C.move g i)
    rw [← he,C.move_number g (C.subset _ hm)]
    exact C.contains (orbit_move g (C.subset _ hm))
  exact h z.property

def blocks (hx : x ≠ 0) : Blocks H C.L.n where
  space := C.space
  nontrivial := C.nontrivial hx
  sum := ⟨C.inj,C.onto⟩
  perm := C.perm
  move := C.move_mem

def system (hx : x ≠ 0) : OrbitBlocks H x where
  t := C.L.n
  B := C.blocks hx
  index := C.L.number x
  mem := C.contains (orbit_self H x)
  fixed := by
    intro T ht he z
    have hl : C.space (C.L.number x) ≤ LinearMap.ker (T - LinearMap.id) := by
      apply Submodule.span_le.mpr
      intro b hb
      obtain ⟨hm,hb'⟩ := Finset.mem_filter.mp hb
      exact sub_eq_zero.mpr (C.fixed T ht he b hm hb')
    exact sub_eq_zero.mp (hl z.property)

end Scan.Colors
end GI.Linear
