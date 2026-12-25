module

public import GITheory.Bound.Linked.Table
public import GITheory.Table.Branches

@[expose] public section

/-!
# Source groups of partial and full solutions

A nonempty entry determines the same subgroup at its source row
regardless of its selected target. This identifies the exact
kernel to adjoin after the top intersection.
-/

namespace GI.Faithful.Linked.System

variable {G Q I X C : Type*} [Group G] [Group Q] (S : System G Q I X)
    (a b : X → C)

def source : Subgroup G where
  carrier := S.solutions a a
  one_mem' := fun _ x _ => by rw [S.points.act_one]
  mul_mem' := by
    intro g h hg hh i x hx
    rw [S.points.act_mul,hg i x hx]
    exact hh _ _ (S.moves g i x hx)
  inv_mem' := by
    intro g hg i x hx
    have he := hg _ _ (S.moves g⁻¹ i x hx)
    rw [S.points.inv_act] at he
    exact he.symm

def localSource (i : I) : Subgroup G where
  carrier := S.entry a a i i
  one_mem' := ⟨by rw [map_one,S.rows.act_one],fun x _ => by rw [S.points.act_one]⟩
  mul_mem' := by
    rintro g h ⟨hg,hg'⟩ ⟨hh,hh'⟩
    refine ⟨by rw [map_mul,S.rows.act_mul,hg,hh],?_⟩
    intro x hx
    rw [S.points.act_mul,hg' _ hx]
    exact hh' _ (S.relocate hg hx)
  inv_mem' := by
    rintro g ⟨hg,hg'⟩
    refine ⟨by rw [map_inv]; exact (S.rows.act_eq_iff _ _ _).mp hg,?_⟩
    intro x hx
    have he := hg' _ (S.back hg hx)
    rw [S.points.inv_act] at he
    exact he.symm

theorem source_iff_mul {w : G} (hw : w ∈ S.solutions a b) (g : G) :
    g ∈ S.source a ↔ g*w ∈ S.solutions a b := by
  change (∀ i, S.holds a a i g) ↔ ∀ i, S.holds a b i (g*w)
  unfold holds
  apply forall_congr'
  intro i
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [S.points.act_mul,← hw _ _ (S.moves g i x hx)]

theorem local_iff_mul {w : G} {i j : I} (hw : w ∈ S.entry a b i j) (g : G) :
    g ∈ S.localSource a i ↔ g*w ∈ S.entry a b i j := by
  have he : S.rows.act i (S.top g) = i ↔ S.rows.act i (S.top (g*w)) = j := by
    rw [map_mul,S.rows.act_mul,← hw.1]
    exact (S.rows.actEquiv (S.top w)).injective.eq_iff.symm
  constructor
  · rintro ⟨hg,hg'⟩
    refine ⟨he.mp hg,fun x hx => ?_⟩
    rw [S.points.act_mul,hg' _ hx]
    exact hw.2 _ (S.relocate hg hx)
  · rintro ⟨hg,hg'⟩
    refine ⟨he.mpr hg,fun x hx => ?_⟩
    rw [hw.2 _ (S.relocate (he.mpr hg) hx),← S.points.act_mul]
    exact hg' _ hx

theorem source_coset {w : G} (hw : w ∈ S.solutions a b) :
    S.solutions a b = RightSet (S.source a) w := by
  ext g
  rw [mem_rightSet,S.source_iff_mul _ _ hw,inv_mul_cancel_right]

theorem entry_group {i j : I} {z : GeneratorCoset G} (hz : z.solutions = S.entry a b i j) :
    listGroup z.generators = S.localSource a i := by
  have hw : z.rep ∈ S.entry a b i j := hz ▸ (show z.rep ∈ z.solutions from mem_rightSet_self _ _)
  ext g
  rw [S.local_iff_mul _ _ hw,← hz,GeneratorCoset.solutions,mul_mem_rightSet]

end GI.Faithful.Linked.System
