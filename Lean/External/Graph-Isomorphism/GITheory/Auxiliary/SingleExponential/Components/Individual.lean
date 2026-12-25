module

public import GITheory.Auxiliary.SingleExponential.Components.Orbit

@[expose] public section

/-!
# Independent comparisons at every pair of primitive idempotents

One identity comparison to the target and one source comparison per
generator suffice at each address. Success is independent across the
addresses. It forces the two supports to agree and to be invariant.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]

omit [Finite W] in
theorem Pass.zero_iff {P R : Family F G W} {x y : W} {g : G} {p r : Wˣ}
    (h : Pass P R x y g p r) : x = 0 ↔ y = 0 := by
  have e := h.eq
  constructor
  · rintro rfl
    rw [zero_mul] at e
    exact r.mul_right_inj.mp (e.symm.trans (mul_zero _).symm)
  · rintro rfl
    rw [mul_zero] at e
    exact p.mul_left_inj.mp (e.trans (zero_mul _).symm)

variable (P R : Family F G W) (x y : W)

def Good (l : List G) (z : Address P R) :=
  1 ∈ solutions P R (cut P R z x) (cut P R z y) ∧
  ∀ i : Fin l.length, l.get i ∈ solutions P R (cut P R z x)
    (cut P R ((motion P R).act z (l.get i)) x)

structure Individual : Prop where
  source : ∀ z : Address P R, ∀ g, g ∈ solutions P R (cut P R z x)
    (cut P R ((motion P R).act z g) x)
  target : ∀ z, 1 ∈ solutions P R (cut P R z x) (cut P R z y)

namespace Individual

theorem criterion (l : List G) (hl : listGroup l = ⊤) :
    Individual P R x y ↔ ∀ z, Good P R x y l z := by
  refine ⟨fun h z => ⟨h.target z,fun i => h.source z (l.get i)⟩,fun h => ?_⟩
  let a := physical P R
  let ρ := motion P R
  let f := fun z => cut P R z x
  have full : a.simultaneous ρ f f = Set.univ := by
    apply (a.full_iff ρ f f l hl).mpr
    refine ⟨fun i => a.identity _,?_⟩
    intro g hg z
    obtain ⟨i,rfl⟩ := List.get_of_mem hg
    exact (h z).2 i
  exact ⟨fun z g => (a.simultaneous_iff ρ f f g).mp (full.symm ▸ Set.mem_univ _) z,
    fun z => (h z).1⟩

variable {P R x y} (h : Individual P R x y)
include h

theorem compare (z : Address P R) (g : G) :
    g ∈ solutions P R (cut P R z x) (cut P R ((motion P R).act z g) y) := by
  simpa only [mul_one] using compose (h.source z g) (h.target _)

theorem support (z : Address P R) : cut P R z x = 0 ↔ cut P R z y = 0 := by
  obtain ⟨_,_,a⟩ := h.target z
  exact a.zero_iff

theorem invariant (z : Address P R) (g : G) :
    cut P R z x = 0 ↔ cut P R ((motion P R).act z g) x = 0 := by
  obtain ⟨_,_,a⟩ := h.source z g
  exact a.zero_iff

end Individual

variable [DecidableEq W]

theorem Orbit.good (o : Orbit P R) (l : List G) (hl : listGroup l = ⊤)
    (h : o.joint x y = Set.univ) (z : Address P R) (hz : z ∈ o.list.points) :
    Good P R x y l z := by
  obtain ⟨i,rfl⟩ := List.get_of_mem hz
  obtain ⟨u,s⟩ := (o.full_iff x y l hl).mp h
  refine ⟨u i,fun j => ?_⟩
  change _ ∈ solutions P R _ (cut P R ((motion P R).act (o.addr i) _) _)
  rw [o.carries]
  exact s _ (List.get_mem _ j) i

end GI.Auxiliary.SingleExponential.Components
