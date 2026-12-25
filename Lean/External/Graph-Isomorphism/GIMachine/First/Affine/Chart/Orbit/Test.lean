module

public import GIMachine.First.Image.Visible
public import GIReduce.Table.Fixed.Coordinates.Reach

@[expose] public section

/-!
# Testing equality of two conjugate factors on visible inputs

For ambient representatives g and h, conjugate the seed by g h⁻¹ and
test membership in the lifted root factor. The faithful action of the
upper subgroup lets us run this test on displayed permutations before
we know the number of factors or have enumerated any quotient.
-/

namespace GI.RAM.First.Affine.Chart.Orbit

open Formula GI.Tables.Fixed

section

variable {d s : ℕ} {G : Type} [Group G] (u : Joint.Section d s G) (w : u.Seed)

theorem compare_iff (g h : G) :
    (u.base.action g * (u.base.action h)⁻¹)⁻¹ * u.upperBase.action w.g *
      ((u.base.action g * (u.base.action h)⁻¹)⁻¹)⁻¹ ∈
        listGroup (w.gens.map u.upperBase.action) ↔ w.moved g = w.moved h := by
  rw [listGroup_map, w.generated, w.same, ← map_inv, ← map_mul, ← map_inv, ← map_inv]
  change u.base.action _ * u.base.action w.g.val * u.base.action _ ∈ _ ↔ _
  rw [← map_mul, ← map_mul]
  exact Subgroup.mem_map_iff_mem u.upperBase.injective (x := u.move (g * h⁻¹) w.g)

theorem point_iff (g h : G) :
    (OrbitTest.action u.shifts w.T).act (OrbitTest.start u.shifts w.T) g =
      (OrbitTest.action u.shifts w.T).act (OrbitTest.start u.shifts w.T) h ↔
    w.moved g = w.moved h := by
  rw [← (OrbitTest.value_injective u.shifts w.T).eq_iff,
    OrbitTest.value_act, OrbitTest.value_act]

end

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (u : ∀ i, Joint.Section (d i) (s i) (G i)) (w : ∀ i, (u i).Seed)

theorem test (hn : Num Γ s) (hm : Scan.Table Γ (fun i => (u i).upperBase.action (w i).g))
    (hr : Image.PermList Γ (fun i => (w i).gens.map (u i).upperBase.action))
    (g h : ∀ i, G i)
    (hg : Scan.Table Γ (fun i => (u i).base.action (g i)))
    (hh : Scan.Table Γ (fun i => (u i).base.action (h i))) :
    Num Γ (fun i => Image.bit ((w i).moved (g i) = (w i).moved (h i))) := by
  have t := (hg.mul (hh.inv hn) hn).inv hn
  apply (hr.member ((t.mul hm hn).mul (t.inv hn) hn) hn).congr
  intro i
  exact congrArg Image.bit (propext (compare_iff (u i) (w i) (g i) (h i)))

end GI.RAM.First.Affine.Chart.Orbit
