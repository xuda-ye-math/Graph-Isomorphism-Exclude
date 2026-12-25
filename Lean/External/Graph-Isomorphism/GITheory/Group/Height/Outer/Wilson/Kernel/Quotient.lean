module

public import GITheory.Group.Height.Outer.Wilson.Kernel.Layers

@[expose] public section

/-!
# Fixed points modulo a normalized subgroup

If a torus element acts without nonidentity fixed points on a root
group, the difference map is injective there. It is surjective on any
stable subgroup of the finite root group. This detects fixed cosets
even when no uniqueness of a product decomposition is known.
-/

namespace GI.Wilson.RootData

open Subgroup

variable {G I F : Type*} [Group G] [Field F] {H : Subgroup G}
    {X : I → Subgroup G} {τ : F ≃+* F} (w : RootData H X τ)

include w in
private theorem difference_injective (i : I) (h : H) (hh : w.χ i h ≠ 1)
    {x y : G} (hx : x ∈ X i) (hy : y ∈ X i)
    (he : x⁻¹ * MulAut.conj h.val x = y⁻¹ * MulAut.conj h.val y) : x = y := by
  have hf : MulAut.conj h.val (x * y⁻¹) = x * y⁻¹ := by
    have hs := congrArg (fun z => x * z * (MulAut.conj h.val y)⁻¹) he
    rw [map_mul,map_inv]
    simpa only [mul_assoc,mul_inv_cancel,mul_inv_cancel_left,mul_one] using hs
  by_contra hn
  exact hh ((w.fixes_iff i h ((X i).mul_mem hx ((X i).inv_mem hy))
    (mt mul_inv_eq_one.mp hn)).mp hf)

include w in
theorem coset_fixed [Finite G] (i : I) (h : H) (hh : w.χ i h ≠ 1)
    (V : Subgroup G) (hs : ∀ y ∈ V, h.val * y * h.val⁻¹ ∈ V)
    (x : G) (hx : x ∈ X i) (he : x⁻¹ * (h.val * x * h.val⁻¹) ∈ V) : x ∈ V := by
  let D := X i ⊓ V
  let f (y : D) : D := ⟨y.val⁻¹ * MulAut.conj h.val y.val,
    D.mul_mem (D.inv_mem y.property) ⟨w.conjugate i h y.property.1,hs _ y.property.2⟩⟩
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (w.difference_injective i h hh a.property.1 b.property.1
      (congrArg (fun y : D => y.val) hab))
  have hm : x⁻¹ * MulAut.conj h.val x ∈ D :=
    ⟨(X i).mul_mem ((X i).inv_mem hx) (w.conjugate i h hx),he⟩
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective hf ⟨_,hm⟩
  have hyx := w.difference_injective i h hh y.property.1 hx (congrArg (fun z : D => z.val) hy)
  exact hyx ▸ y.property.2

end GI.Wilson.RootData
