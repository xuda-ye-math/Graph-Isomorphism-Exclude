module

public import GIReduce.Vector.Affine.Factors.System

@[expose] public section

/-!
# One orbit for the entire affine equation

Conjugates of any nonidentity element of the visible chief group
generate it. The lifts need only be equivariant modulo the silent
denominator. No decomposition of the vector space is used.
-/

set_option autoImplicit false
namespace GI.LogSquared.Affine
open GI.Vector.Affine GI.FiniteAlgebra Subgroup
variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}

structure Rows (w : x.Seed) (m : ℕ) where
  action : RightAction N.G (Fin m)
  tag : Fin m → N.G
  inside : ∀ i, tag i ∈ w.U
  visible : ∃ i, w.q (tag i) ≠ 1
  move : ∀ i g, w.q (tag (action.act i g)) = w.q (g⁻¹ * tag i * g)

namespace Rows
variable (R : Rows w m)

def markers := Set.range (w.q ∘ R.tag)

theorem conjugate (g : N.G ⧸ w.B) : Set.MapsTo (MulAut.conj g) R.markers R.markers := by
  obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective w.B g
  rintro _ ⟨i,rfl⟩
  refine ⟨R.action.act i h⁻¹,?_⟩
  simp only [Function.comp_apply,R.move,inv_inv,map_mul,map_inv]
  rfl

instance closed : (closure R.markers).Normal where
  conj_mem y hy g := by
    change MulAut.conj g y ∈ closure R.markers
    have h : closure R.markers ≤ (closure R.markers).comap (MulAut.conj g).toMonoidHom :=
      (closure_le _).mpr fun _ hz => subset_closure (R.conjugate g hz)
    exact h hy

theorem generates : closure R.markers = w.S := by
  have hl : closure R.markers ≤ w.S := by
    apply (closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact mem_map_of_mem w.q (R.inside i)
  apply (w.chief.section_minimal.minimal _ inferInstance hl).resolve_left
  obtain ⟨i,hi⟩ := R.visible
  exact fun h => hi (mem_bot.mp (h ▸ (show w.q (R.tag i) ∈ closure R.markers from
    subset_closure ⟨i,rfl⟩)))

theorem lift_le (A : Subgroup N.G) (hb : w.B ≤ A) (ht : ∀ i, R.tag i ∈ A) : w.U ≤ A := by
  have h : w.S ≤ A.map w.q := by
    rw [← R.generates]
    apply (closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact mem_map_of_mem _ (ht i)
  intro g hg
  have hx : g ∈ (A.map w.q).comap w.q := h (mem_map_of_mem w.q hg)
  rwa [comap_map_eq_self (by rw [show w.q.ker = w.B from QuotientGroup.ker_mk' _]; exact hb)] at hx

end Rows
end GI.LogSquared.Affine
