module

public import GIE.Seeds.Escape
public import GIE.Trees.Choice

@[expose] public section

/-! # A coherent class in every nonempty connected remainder -/

noncomputable section
namespace GIE.Structure

open GIE.Flow GIE.Packing GIE.Pieces GIE.Cores GIE.Closure GIE.Trees
open scoped Classical
variable {n h b t : ℕ} {C : Cut n} {x y : Fin n}

open GIE.Saturation GIE.Seeds

/-- Use a counterexample of minimum active closure size, keeping the
ambient palette and its counting identities throughout. -/
theorem seed_class (hh : 0 < h) (ht : 3*h^3 ≤ t)
    (wide : 144*(Setup.scale h)^2*h ≤ t) : SeedClass h t := by
  intro n C eg u p c a
  classical
  obtain ⟨i,w⟩ := u
  let V := Finset.univ.filter C.rest
  have v : V.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩⟩
  obtain ⟨x,l,r⟩ := Finset.exists_min_image V (fun y => (fixed C t c y).card) v
  refine ⟨x,?_⟩
  by_contra z
  exact Setup.impossible ⟨C,c,t,h,hh,ht,eg,p,a,x,(Finset.mem_filter.mp l).2,
    fun y q => r y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩),z⟩ wide

/-- An analysis threshold. It is not given as advice to the machine. -/
def width (h : ℕ) := 128*h

theorem wide (h : ℕ) : 144*(Setup.scale h)^2*h ≤ degree (width h) := by
  have a : degree (width h) = 512 * (Setup.scale h)^2 * h := by
    unfold degree width Setup.scale
    ring
  rw [a]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem tall (h : ℕ) : 3*h^3 ≤ degree (width h) := by
  by_cases e : h = 0
  · simp [e]
  have a : 3*h^3 ≤ 128^5*h^5 :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 5))
  simpa only [degree,width,Nat.mul_pow] using a

theorem seed_width (hh : 3 ≤ h) : SeedClass h (degree (width h)) :=
  seed_class (by omega) (tall h) (wide h)

end GIE.Structure
