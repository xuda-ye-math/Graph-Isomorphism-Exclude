module

public import GITheory.Group.Height.Bands.Split

@[expose] public section

/-!
# Perfectness of the scheduled nonabelian parts

On each selected slot the whole band maps onto the corresponding
simple group. Lift the values of its elements independently inside
the derived subgroup of that band. Detection gives equality.
-/

namespace GI.Height

open Function Subgroup

variable {G : Type} [Group G] [Finite G] {b : Bool}

theorem band_onto {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (p : G →* T) (hp : Surjective p) (hb : late T = b) : (band G b).map p = ⊤ := by
  apply top_unique
  intro t _
  obtain ⟨g,rfl⟩ := hp t
  obtain ⟨y,hy,he⟩ := Slot.select g b
  exact ⟨y,hy,he T p hp hb⟩

namespace Layer

omit [Finite G] in
theorem detects (h : Layer G) {x y : G} (hx : x ∈ commutator G)
    (hy : y ∈ commutator G) (he : ∀ i : Slot G, i.project x = i.project y) : x = y := by
  apply mul_inv_eq_one.mp
  apply h _ ((commutator G).mul_mem hx ((commutator G).inv_mem hy))
  intro T _ _ _ p hp
  let i := Slot.ofMap p hp
  have hk : i.project (x*y⁻¹) = 1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
  exact MonoidHom.mem_ker.mp (show x*y⁻¹ ∈ p.ker from i.kernel.le (MonoidHom.mem_ker.mpr hk))

theorem band_perfect (h : Layer G) (b : Bool) : Group.IsPerfect (band G b) := by
  let V := band G b
  let s := {i : Slot G | late i.T = b}
  have hv : ⁅V,V⁆ ≤ V := commutator_le_self _
  have him (i : Slot G) (hi : i ∈ s) : ⁅V,V⁆.map i.project = ⊤ := by
    rw [Subgroup.map_commutator,show V.map i.project = ⊤ from band_onto _ i.onto hi,
      ← commutator_def,Group.IsPerfect.commutator_eq_top]
  apply Subgroup.isPerfect_iff.mpr
  apply le_antisymm hv
  intro x hx
  obtain ⟨y,hy,he⟩ := Simple.lift_diagonal (fun i : Slot G => i.project) s (Set.toFinite s)
    (fun i _ => i.simple) (fun i _ => i.perfect) (fun i _ => i.onto) ⁅V,V⁆ him _
    (Simple.OnDiagonals.of_element _ _ x)
  have heq : y = x := by
    apply h.detects (hv hy).1 hx.1
    intro i
    by_cases hi : late i.T = b
    · exact he i hi
    exact ((hv hy).2 _ i.project i.onto hi).trans (hx.2 _ i.project i.onto hi).symm
  exact heq ▸ hy

end Layer
end GI.Height
