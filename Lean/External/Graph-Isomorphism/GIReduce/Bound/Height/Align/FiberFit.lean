module

public import GIReduce.Bound.Height.Align.Pullback

@[expose] public section

/-!
# Installing raw correlated data in the fiber product

Project every malformed entry to the identity. On any coset whose
solutions belong to the fiber product, all original entries survive.
This construction never needs a proof of oracle correctness to run.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Tables

variable {d : ℕ} {j : Internal d} (F : Frame j)

def fiberTest (p : j.cover.group × j.cover.group) :=
  j.base.domain.member F.generators (p.1 * p.2⁻¹)

theorem fiberTest_iff (p : j.cover.group × j.cover.group) :
    F.fiberTest p ↔ p ∈ F.Fiber := by
  rw [F.fiber_iff]
  exact (j.base.domain.member_iff _ _).trans (by erw [F.generated]; rfl)

def fit (p : j.cover.group × j.cover.group) : F.Fiber :=
  if h : F.fiberTest p then ⟨p,(F.fiberTest_iff _).mp h⟩ else 1

theorem fit_exact (p : j.cover.group × j.cover.group) (hp : p ∈ F.Fiber) :
    F.Fiber.subtype (F.fit p) = p := by
  rw [fit,dite_eq_left ((F.fiberTest_iff _).mpr hp)]
  rfl

variable (z : GeneratorCoset (j.cover.group × j.cover.group))

def fitCoset : GeneratorCoset F.Fiber where
  generators := Fibers.compress F.numberedFiber (z.generators.map F.fit)
  rep := F.fit z.rep

theorem fitCoset_length : (F.fitCoset z).generators.length ≤ (j.degree+j.degree)^2 :=
  Fibers.compress_length _ _

theorem fitCoset_exact (hz : z.solutions ⊆ F.Fiber) :
    F.Fiber.subtype '' (F.fitCoset z).solutions = z.solutions := by
  have hr : z.rep ∈ F.Fiber := hz (mem_rightSet_self _ _)
  have hg (p) (hp : p ∈ z.generators) : p ∈ F.Fiber :=
    (F.Fiber.mul_mem_cancel_right hr).mp
      (hz (show p*z.rep ∈ z.solutions from
        (mul_mem_rightSet _ _ _).mpr (Subgroup.subset_closure hp)))
  have he : (z.generators.map F.fit).map F.Fiber.subtype = z.generators := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun p hp => F.fit_exact p (hg p hp))).trans
      (List.map_id _)
  change _ '' RightSet (listGroup (Fibers.compress _ _)) (F.fit z.rep) = _
  rw [Fibers.compress_exact,project_coset,← listGroup_map,he,F.fit_exact _ hr]
  rfl

end GI.Faithful.Ordinary.Frame
