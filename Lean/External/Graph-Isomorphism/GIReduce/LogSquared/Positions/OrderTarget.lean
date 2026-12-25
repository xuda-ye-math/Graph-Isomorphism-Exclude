module

public import GITheory.Group.Services.Search.Domain

@[expose] public section

/-! # Select the first attainable image in a right coset -/

noncomputable section
set_option autoImplicit false
namespace GI.Service.Domain.Ordered

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] (D : Domain G X)
variable (s : List G)

def hit (x : X) (u : G) (y : X) : Option G :=
  ((Sift.orbitReps D.ρ x s).map (· * u)).find? (fun g => decide (D.ρ.act x g = y))

theorem hit_spec {x y : X} {u g : G} (e : hit D s x u y = some g) :
    g ∈ RightSet (listGroup s) u ∧ D.ρ.act x g = y := by
  unfold hit at e
  have test := List.find?_some e
  refine ⟨?_,of_decide_eq_true test⟩
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
  exact (mul_mem_rightSet _ _ _).mpr (Sift.orbitReps_inside _ _ _ w hw)

theorem hit_iff (x : X) (u : G) (y : X) :
    (hit D s x u y).isSome = true ↔
    ∃ g ∈ RightSet (listGroup s) u, D.ρ.act x g = y := by
  constructor
  · intro he
    obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp he
    exact ⟨g,hit_spec D s hg⟩
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨w,hw,ew⟩ := Sift.orbitReps_complete D.ρ x s (mem_rightSet.mp hg)
    cases e : hit D s x u (D.ρ.act x g) with
    | some => rfl
    | none =>
      exact False.elim (List.find?_eq_none.mp e (w*u) (List.mem_map.mpr ⟨w,hw,rfl⟩)
        (decide_eq_true (by rw [D.ρ.act_mul,ew,← D.ρ.act_mul,inv_mul_cancel_right])))

def target (x : X) (u : G) :=
  (D.points.find? fun y => (hit D s x u y).isSome).getD x

theorem target_found (x : X) (u : G) :
    D.points.find? (fun y => (hit D s x u y).isSome) = some (target D s x u) := by
  unfold target
  cases e : D.points.find? (fun y => (hit D s x u y).isSome) with
  | some => rfl
  | none =>
    exact False.elim (List.find?_eq_none.mp e _ (D.covers (D.ρ.act x u))
      ((hit_iff D s x u _).mpr ⟨u,mem_rightSet_self _ _,rfl⟩))

def step (x : X) (u : G) := (hit D s x u (target D s x u)).getD 1

theorem step_spec (x : X) (u : G) :
    step D s x u ∈ RightSet (listGroup s) u ∧
    D.ρ.act x (step D s x u) = target D s x u := by
  have ok := List.find?_some (target_found D s x u)
  obtain ⟨g,e⟩ := Option.isSome_iff_exists.mp ok
  unfold step
  rw [e,Option.getD_some]
  exact hit_spec D s e

theorem target_eq {t : List G} {u v : G} (he : RightSet (listGroup s) u =
    RightSet (listGroup t) v) (x : X) : target D s x u = target D t x v := by
  have eq : (fun y => (hit D s x u y).isSome) = (fun y => (hit D t x v y).isSome) := by
    funext y
    apply Bool.eq_iff_iff.mpr
    rw [hit_iff,hit_iff,he]
  unfold target
  rw [eq]

end GI.Service.Domain.Ordered
end
