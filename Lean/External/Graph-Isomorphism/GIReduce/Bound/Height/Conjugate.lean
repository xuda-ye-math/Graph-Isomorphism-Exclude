module

public import GITheory.Group.Maps.Actions
public import GITheory.Group.Services.Search.Constraints

@[expose] public section

/-!
# Simultaneous conjugacy of two maps onto a simple group

A faithful permutation representation of a simple group is faithful
on any orbit with more than one point. Given one image on such an
orbit, the conjugacy equations prescribe all other images there.
Point constraints therefore reduce the search to at most n² trials,
even if the supplied permutation action has additional orbits.
-/

namespace GI.Height.Compute

open Service Subgroup Function

variable {G T X : Type} [Group G] [Group T] (p q : G →* T) (s : List G)

def Conjugates (t : T) : Prop :=
  ∀ g, q g = t * p g * t⁻¹

theorem conjugates_iff (hs : listGroup s = ⊤) (t : T) :
    Conjugates p q t ↔ ∀ g ∈ s, q g = t * p g * t⁻¹ := by
  refine ⟨fun h g _ => h g,fun h => ?_⟩
  have he : Set.EqOn q ((MulAut.conj t).toMonoidHom.comp p) {g | g ∈ s} := fun _ hg => h _ hg
  exact fun g => MonoidHom.eqOn_closure he (show g ∈ listGroup s from hs.ge (mem_top _))

namespace Orbit

variable (D : Domain T X)

theorem faithful_orbit [IsSimpleGroup T] :
    ∃ x : X, ∀ a b : T, (∀ r : T, D.ρ.act (D.ρ.act x r) a = D.ρ.act (D.ρ.act x r) b) → a = b := by
  obtain ⟨g,hg⟩ := exists_ne (1 : T)
  have hx : ∃ x : X, D.ρ.act x g ≠ x := by
    by_contra! he
    exact hg (D.ρ.eq_of_act_eq D.faithful fun x => (he x).trans (D.ρ.act_one x).symm)
  obtain ⟨x,hx⟩ := hx
  have hn := (inferInstance : (D.ρ.stabilizer x).normalCore.Normal)
  have hbot : (D.ρ.stabilizer x).normalCore = ⊥ :=
    hn.eq_bot_or_eq_top.resolve_right fun he => hx (normalCore_le _ (he.ge (mem_top g)))
  refine ⟨x,fun a b h => mul_inv_eq_one.mp (mem_bot.mp (hbot.le ?_))⟩
  intro r
  rw [D.ρ.mem_stabilizer,D.ρ.act_mul,D.ρ.act_mul,D.ρ.act_mul,h,D.ρ.act_inv,D.ρ.act_inv]

variable [Fintype X] [DecidableEq X] [DecidableEq T]

def constraints (x y : X) :=
  (Sift.orbitReps (D.ρ.comap p) x s).map fun r =>
    (D.ρ.act x (p r),D.ρ.act y (q r))

omit [DecidableEq T] in
theorem constraints_length (x y : X) :
    (constraints p q s D x y).length ≤ Fintype.card X := by
  rw [constraints,List.length_map]
  exact Sift.orbitReps_length _ _ _

def candidates :=
  (D.points ×ˢ D.points).filterMap fun z =>
    D.seek (constraints p q s D z.1 z.2) (s.map p) 1

theorem length :
    (candidates p q s D).length ≤ Fintype.card X ^ 2 := by
  apply (List.length_filterMap_le _ _).trans
  rw [List.length_product,D.length,pow_two]

theorem complete [IsSimpleGroup T] (hs : listGroup s = ⊤) (hp : Surjective p)
    {t : T} (ht : Conjugates p q t) : t⁻¹ ∈ candidates p q s D := by
  obtain ⟨x,hx⟩ := faithful_orbit D
  let y := D.ρ.act x t⁻¹
  let l := constraints p q s D x y
  have he : t⁻¹ ∈ D.target (s.map p) 1 l := by
    constructor
    · rw [mem_rightSet,listGroup_map,hs,Subgroup.map_top_of_surjective _ hp]
      exact mem_top _
    intro a ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    change D.ρ.act (D.ρ.act x (p r)) t⁻¹ = D.ρ.act (D.ρ.act x t⁻¹) (q r)
    rw [← D.ρ.act_mul,← D.ρ.act_mul,ht r,← mul_assoc,inv_mul_cancel_left]
  have hfound := D.seek_correct (s.map p) 1 l
  obtain ⟨u,hu⟩ := hfound.2 _ he
  have heq : u = t⁻¹ := by
    apply hx
    intro a
    obtain ⟨g,rfl⟩ := hp a
    obtain ⟨r,hr,hg⟩ := Sift.orbitReps_complete (D.ρ.comap p) x s
      (show g ∈ listGroup s from hs.ge (mem_top g))
    have hm : (D.ρ.act x (p r),D.ρ.act y (q r)) ∈ l := List.mem_map.mpr ⟨r,hr,rfl⟩
    change D.ρ.act x (p r) = D.ρ.act x (p g) at hg
    rw [← hg]
    exact ((hfound.1 u hu).2 _ hm).trans (he.2 _ hm).symm
  refine List.mem_filterMap.mpr ⟨(x,y),List.mem_product.mpr ⟨D.covers _,D.covers _⟩,?_⟩
  rw [← heq]
  exact hu

end Orbit
end GI.Height.Compute

