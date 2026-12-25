module

public import GITheory.Bound.Rows.Counts
public import GITheory.Table.Closure

@[expose] public section

/-!
# The histogram table on a projection image

The row action uses an arbitrary explicit right inverse of the
projection. Different choices act identically on kernel orbits.
-/

namespace GI.Faithful.Rows

open GI.Tables.Fixed

variable {G Q : Type} [Group G] [Group Q] {n : ℕ} {ρ : RightAction G (Fin n)}
    (f : G →* Q) (pick : Q → G) (hp : ∀ y, f (pick y) = y)
    (p : OrbitLayer ρ f.ker) (a b : Fin n → Bool)

theorem parent_eq (i : Fin p.count) {g h : G} (he : f g = f h) :
    p.action.act i g = p.action.act i h := by
  have hk : g * h⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  have hu := (p.action.ker_iff_fixed _).mp (p.kernel hk) i
  rw [p.action.act_mul] at hu
  exact ((p.action.act_eq_iff _ _ h).mpr hu).symm

def down : RightAction Q (Fin p.count) where
  act i y := p.action.act i (pick y)
  act_one i := (parent_eq f p i (g := pick 1) (h := 1)
    ((hp _).trans (map_one f).symm)).trans (p.action.act_one i)
  act_mul i g h := by
    rw [← p.action.act_mul]
    exact parent_eq f p i (by rw [map_mul,hp,hp,hp])

theorem down_act (i : Fin p.count) (g : G) :
    (down f pick hp p).act i (f g) = p.action.act i g :=
  parent_eq f p i (hp _)

def candidate : Set Q :=
  Matches (down f pick hp p) (stringTable (down f pick hp p) (histogram p a) (histogram p b))

theorem candidate_iff (g : G) :
    f g ∈ candidate f pick hp p a b ↔
    ∀ i, histogram p a i = histogram p b (p.action.act i g) := by
  simp only [candidate,stringTable_iff,down_act]

theorem necessary (g : G) (h : ∀ x, a x = b (ρ.act x g)) :
    f g ∈ candidate f pick hp p a b :=
  (candidate_iff f pick hp p a b g).mpr (count_test p a b g h)

theorem exact_test (h : f.ker ≤ ρ.colorStabilizer a) (g : G) :
    f g ∈ candidate f pick hp p a b ↔ ∀ x, a x = b (ρ.act x g) :=
  (candidate_iff f pick hp p a b g).trans (count_iff p a b h g).symm

end GI.Faithful.Rows
