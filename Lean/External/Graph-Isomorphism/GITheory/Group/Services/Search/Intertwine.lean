module

public import GITheory.Group.Services.Search.Constraints

@[expose] public section

/-!
# Imposing commutation on an orbit

Once the image of one point is prescribed the images on its entire
orbit are forced. Check the images of the transversal points and their
neighbors under generator letters. This works even when two proposed
words send the point to the same source and distinct targets.
-/

namespace GI.Service.Domain

variable {G X : Type*} [Group G] (D : Domain G X) (K : Subgroup G) (x : X)

def Across (y : X) (g : G) : Prop :=
  ∀ h ∈ K, D.ρ.act (D.ρ.act x h) g = D.ρ.act y h

def Local (g : G) : Prop := D.Across K x (D.ρ.act x g) g

theorem Across.image {K : Subgroup G} {x y : X} {g : G} (h : D.Across K x y g) :
    D.ρ.act x g = y := by
  simpa using h 1 K.one_mem

theorem Across.local {K : Subgroup G} {x y : X} {g : G} (h : D.Across K x y g) :
    D.Local K x g := by
  rw [Local,Across.image D h]
  exact h

theorem after {r g : G} (hr : r ∈ K) (hg : D.Local K x g) :
    D.Local K (D.ρ.act x r) g := by
  intro a ha
  rw [← D.ρ.act_mul x r a,hg _ (K.mul_mem hr ha),hg _ hr,D.ρ.act_mul]

theorem cancel {g h : G} (hg : D.Local K x g) (hh : D.Local K x h) (he : g*h⁻¹ ∈ K) :
    D.Local K x (g*h⁻¹) := by
  intro a ha
  apply (D.ρ.actEquiv h).injective
  simp only [RightAction.actEquiv_apply]
  rw [D.after K x he hh a ha,← D.ρ.act_mul,← D.ρ.act_mul _ (g*h⁻¹),inv_mul_cancel_right]
  exact hg a ha

theorem multiply {r g : G} (hr : r ∈ K) (h : D.Local K x r) (hg : D.Local K x g) :
    D.Local K x (r*g) := by
  intro a ha
  rw [D.ρ.act_mul,h a ha,D.after K x hr hg a ha,D.ρ.act_mul x]

def eligible (s : List G) (u : G) : Set G :=
  {g | g ∈ RightSet (listGroup s) u ∧ D.Local K x g}

theorem closed {s : List G} (u : G) (hle : listGroup s ≤ K) :
    TernaryClosed (D.eligible K x s u) := by
  intro g h t hg hh ht
  have hm := hle (mem_rightSet.mp (show g ∈ RightSet (listGroup s) h from
    rightSet_eq_of_mem hh.1 ▸ hg.1))
  exact ⟨rightSet_ternary _ _ hg.1 hh.1 ht.1,
    D.multiply K x hm (D.cancel K x hg.2 hh.2 hm) ht.2⟩

variable [DecidableEq X] [Fintype X]

def requests (t : List G) (y : X) : List (X × X) :=
  (Sift.orbitReps D.ρ x t).flatMap fun r => (1 :: Sift.letters t).map fun a =>
    (D.ρ.act x (r*a),D.ρ.act y (r*a))

theorem request_length (t : List G) (y : X) :
    (D.requests x t y).length ≤ Fintype.card X * (2*t.length+1) := by
  simp only [requests,List.length_flatMap,List.length_map,List.length_cons,Sift.letters_length,
    List.map_const',List.sum_replicate,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Sift.orbitReps_length _ _ _)

theorem across_iff (t : List G) (y : X) (g : G) :
    D.Across (listGroup t) x y g ↔
      ∀ p ∈ D.requests x t y, D.ρ.act p.1 g = p.2 := by
  constructor
  · intro h p hp
    obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp hp
    obtain ⟨a,ha₂,rfl⟩ := List.mem_map.mp ha
    apply h
    apply (listGroup t).mul_mem (Sift.orbitReps_inside _ _ _ _ hr)
    rcases List.mem_cons.mp ha₂ with rfl|ha
    · exact (listGroup t).one_mem
    exact Sift.letters_mem ha
  intro h
  have hh (r : G) (hr : r ∈ Sift.orbitReps D.ρ x t) (a : G) (ha : a ∈ 1 :: Sift.letters t) :
      D.ρ.act (D.ρ.act x (r*a)) g = D.ρ.act y (r*a) :=
    h _ (List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨a,ha,rfl⟩⟩)
  have hv (r : G) (hr : r ∈ Sift.orbitReps D.ρ x t) :
      D.ρ.act (D.ρ.act x r) g = D.ρ.act y r :=
    by simpa only [mul_one] using hh r hr 1 List.mem_cons_self
  intro u hu
  apply Sift.word_induction hu (hv 1 (Sift.orbitReps_one _ _ _))
  intro v hv' a ha he
  obtain ⟨r,hr,hrv⟩ := Sift.orbitReps_complete D.ρ x t hv'
  have hy := (hv r hr).symm.trans ((congrArg (fun z => D.ρ.act z g) hrv).trans he)
  rw [D.ρ.act_mul,← hrv,← D.ρ.act_mul x r a,hh r hr a (List.mem_cons_of_mem _ ha),D.ρ.act_mul,hy,
    ← D.ρ.act_mul]

end GI.Service.Domain
