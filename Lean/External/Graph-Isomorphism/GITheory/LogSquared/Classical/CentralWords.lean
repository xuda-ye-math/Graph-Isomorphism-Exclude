module

public import GITheory.LogSquared.Classical.Pullback
public import GITheory.Group.Sift.Orbit
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

/-!
# Reading a section on the commutators of a perfect group

The inputs are arbitrary representatives, with no scalar normalization
at the identity. The commutators are independent of those choices.
-/

namespace GI.LogSquared.Classical.Words
open scoped commutatorElement

variable {G H E : Type*} [Group G] [Group H] [Group E]

theorem cancellation {x y a b : E} (ha : a ∈ Subgroup.center E)
    (hb : b ∈ Subgroup.center E) : ⁅x*a,y*b⁆ = ⁅x,y⁆ := by
  have h₁ : ⁅a,y*b⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp ha _).symm
  have h₂ : ⁅x,b⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp hb _)
  rw [commutatorElement_mul_left_eq_conj_mul,h₁,mul_one,mul_inv_cancel,one_mul,
    commutatorElement_mul_right_eq_mul_conj,h₂,mul_one,mul_inv_cancel_right]

theorem recover (f : E →* G) (hc : f.ker ≤ Subgroup.center E)
    (σ : G →* E) (hs : ∀ x, f (σ x) = x) (a : G → E) (ha : ∀ x, f (a x) = x)
    (x y : G) : ⁅a x,a y⁆ = σ ⁅x,y⁆ := by
  have h (x : G) : (σ x)⁻¹ * a x ∈ Subgroup.center E :=
    hc (MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,ha,hs,inv_mul_cancel]))
  simpa only [mul_inv_cancel_left,map_commutatorElement] using cancellation (x := σ x)
    (y := σ y) (h x) (h y)

def tag (r : G → H) (x : G) : G × H := (x,r x)

def seeds (r : G → H) (s : List G) : List (G × H) :=
  s.flatMap fun x => s.map fun y => ⁅tag r x, tag r y⁆

theorem seed_length (r : G → H) (s : List G) :
    (seeds r s).length = s.length^2 := by
  simp [seeds,List.length_flatMap,sq]

theorem seed_mem {r : G → H} {s : List G} {z : G × H} :
    z ∈ seeds r s ↔ ∃ x ∈ s, ∃ y ∈ s, (⁅x,y⁆,⁅r x,r y⁆) = z := by
  simp only [seeds,List.mem_flatMap,List.mem_map]
  rfl

end GI.LogSquared.Classical.Words
