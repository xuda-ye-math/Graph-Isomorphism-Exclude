module

public import GITheory.Table.Closure
public import GITheory.Table.Branches

@[expose] public section

/-!
# Testing a coset against a ternary-closed constraint

A representative and each generator times that representative
generate the entire coset under the ternary operation. The three
single-variable fibers of a rectangle test are ternary closed,
including the middle variable with its reversed product order.
-/

namespace GI.Faithful.Linked

variable {G : Type*} [Group G] {Z : Set G} (hZ : TernaryClosed Z)

abbrev Answer (G : Type*) := Option (GeneratorCoset G)

abbrev values (z : Answer G) := (GeneratorCoset.interpret z).solutions

def samples : Answer G → List G
  | none => []
  | some z => z.rep :: z.generators.map (· * z.rep)

theorem sample_mem {z : Answer G} {g : G} (hg : g ∈ samples z) : g ∈ values z := by
  cases z with
  | none => contradiction
  | some z =>
    change g ∈ z.solutions
    rcases List.mem_cons.mp hg with h | h
    · exact h ▸ (show z.rep ∈ z.solutions from mem_rightSet_self _ _)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact (mul_mem_rightSet _ _ _).mpr (Subgroup.subset_closure hy)

include hZ

theorem sample_cover (z : Answer G) (h : ∀ g ∈ samples z, g ∈ Z) : values z ⊆ Z := by
  cases z with
  | none => exact Set.empty_subset _
  | some z =>
    have hr := h _ (List.mem_cons_self ..)
    obtain ⟨K,hK⟩ := ternary_is_rightSet hZ hr
    have hs : listGroup z.generators ≤ K := by
      apply (Subgroup.closure_le _).mpr
      intro g hg
      apply (mul_mem_rightSet g z.rep K).mp
      rw [← hK]
      exact h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g,hg,rfl⟩))
    rw [hK]
    exact fun _ hx => hs hx

theorem ternary_left (h k : G) : TernaryClosed {g | g*h⁻¹*k ∈ Z} := by
  intro x y z hx hy hz
  change x*y⁻¹*z*h⁻¹*k ∈ Z
  have he := hZ (show x*h⁻¹*k ∈ Z from hx) hy hz
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left] using he

theorem ternary_middle (g k : G) : TernaryClosed {h | g*h⁻¹*k ∈ Z} := by
  intro x y z hx hy hz
  change g*(x*y⁻¹*z)⁻¹*k ∈ Z
  have he := hZ (show g*z⁻¹*k ∈ Z from hz) hy hx
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left] using he

theorem ternary_right (g h : G) : TernaryClosed {k | g*h⁻¹*k ∈ Z} := by
  intro x y z hx hy hz
  change g*h⁻¹*(x*y⁻¹*z) ∈ Z
  have he := hZ (show g*h⁻¹*x ∈ Z from hx) hy hz
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left] using he

theorem samples_rectangle (u v w : Answer G)
    (hs : ∀ g ∈ samples u, ∀ h ∈ samples v, ∀ k ∈ samples w, g*h⁻¹*k ∈ Z)
    {g h k : G} (hg : g ∈ values u) (hh : h ∈ values v) (hk : k ∈ values w) :
    g*h⁻¹*k ∈ Z := by
  refine sample_cover (ternary_left hZ h k) u (fun x hx => ?_) hg
  refine sample_cover (ternary_middle hZ x k) v (fun y hy => ?_) hh
  exact sample_cover (ternary_right hZ x y) w (hs x hx y hy) hk

end GI.Faithful.Linked
