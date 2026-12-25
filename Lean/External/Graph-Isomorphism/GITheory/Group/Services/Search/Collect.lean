module

public import GITheory.Group.Services.Search.Intertwine

@[expose] public section

/-!
# Joining all successful images of one point

There is at most one trial per target point. After one successful
trial, the pointwise stabilizer of the orbit together with differences
of the returned transporters generates the full stabilizer coset.
-/

namespace GI.Service.Domain

variable {G X : Type*} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (t : List G) (x : X) (s : List G) (u : G)

def trials : List G := D.points.filterMap fun y => D.seek (D.requests x t y) s u

theorem trials_length : (D.trials t x s u).length ≤ Fintype.card X :=
  (List.length_filterMap_le _ _).trans D.length.le

theorem trial_mem {g : G} (hg : g ∈ D.trials t x s u) :
    g ∈ D.eligible (listGroup t) x s u := by
  obtain ⟨y,_,he⟩ := List.mem_filterMap.mp hg
  obtain ⟨hm,ht⟩ := (D.seek_correct s u (D.requests x t y)).1 g he
  have ha := (D.across_iff x t y g).mpr ht
  exact ⟨hm,Across.local D ha⟩

theorem trial_covers {g : G} (hg : g ∈ D.eligible (listGroup t) x s u) :
    ∃ h ∈ D.trials t x s u, D.Across (listGroup t) x (D.ρ.act x g) h := by
  let y := D.ρ.act x g
  have he := D.seek_correct s u (D.requests x t y)
  obtain ⟨h,hh⟩ := he.2 g ⟨hg.1,(D.across_iff _ _ _ _).mp hg.2⟩
  exact ⟨h,List.mem_filterMap.mpr ⟨y,D.covers _,hh⟩,
    (D.across_iff _ _ _ _).mpr (he.1 h hh).2⟩

omit [DecidableEq G] in
theorem orbit_kernel (g : G) :
    g ∈ listGroup (D.pointwise ((Sift.orbitReps D.ρ x t).map (D.ρ.act x)) s) ↔
      g ∈ listGroup s ∧ ∀ a ∈ listGroup t, D.ρ.act (D.ρ.act x a) g = D.ρ.act x a := by
  rw [D.pointwise_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h a ha
    obtain ⟨r,hr,he⟩ := Sift.orbitReps_complete D.ρ x t ha
    rw [← he]
    exact h _ (List.mem_map_of_mem hr)
  intro h y hy
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
  exact h _ (Sift.orbitReps_inside _ _ _ _ hr)

def join (w : G) (l : List G) : List G := D.reduce
  (D.pointwise ((Sift.orbitReps D.ρ x t).map (D.ρ.act x)) s ++ l.map (· * w⁻¹))

theorem join_eq (hle : listGroup s ≤ listGroup t) (w : G)
    (hw : w ∈ D.trials t x s u) :
    RightSet (listGroup (D.join t x s w (D.trials t x s u))) w =
      D.eligible (listGroup t) x s u := by
  let P := D.eligible (listGroup t) x s u
  have hc : TernaryClosed P := D.closed _ _ _ hle
  have hm : w ∈ P := D.trial_mem t x s u hw
  let W := translatedSubgroup hc hm
  let L := D.pointwise ((Sift.orbitReps D.ρ x t).map (D.ρ.act x)) s
  let R := D.trials t x s u
  have sub : listGroup L ≤ W := by
    intro g hg
    obtain ⟨hgs,hgf⟩ := (D.orbit_kernel t x s g).mp hg
    change g*w ∈ P
    constructor
    · rw [rightSet_eq_of_mem hm.1,mul_mem_rightSet]
      exact hgs
    intro a ha
    have hgx : D.ρ.act x g = x := by simpa using hgf 1 (listGroup t).one_mem
    rw [D.ρ.act_mul,hgf a ha,D.ρ.act_mul x,hgx]
    exact hm.2 _ ha
  have he : listGroup (L ++ R.map (· * w⁻¹)) = W := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact sub (Subgroup.subset_closure hz)
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      change a * w⁻¹ * w ∈ P
      rw [inv_mul_cancel_right]
      exact D.trial_mem t x s u ha
    intro g hg
    have hz : g*w ∈ P := hg
    obtain ⟨r,hr,he⟩ := D.trial_covers t x s u hz
    have hrp : r ∈ P := D.trial_mem t x s u hr
    have hk : g*w*r⁻¹ ∈ listGroup L := by
      rw [D.orbit_kernel]
      refine ⟨mem_rightSet.mp ((rightSet_eq_of_mem hrp.1) ▸ hz.1),?_⟩
      intro a ha
      rw [D.ρ.act_mul,hz.2 a ha,← he a ha,D.ρ.act_inv]
    have hinc : listGroup L ≤ listGroup (L ++ R.map (· * w⁻¹)) :=
      Subgroup.closure_mono (fun _ h => List.mem_append_left _ h)
    have hdiff : r*w⁻¹ ∈ listGroup (L ++ R.map (· * w⁻¹)) :=
      Subgroup.subset_closure (List.mem_append_right _ (List.mem_map_of_mem hr))
    have hv := (listGroup _).mul_mem (hinc hk) hdiff
    rwa [← mul_assoc,inv_mul_cancel_right,mul_inv_cancel_right] at hv
  rw [join,D.reduce_eq,he]
  exact rightSet_translatedSubgroup hc hm

end GI.Service.Domain
