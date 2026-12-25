module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Small

@[expose] public section

/-!
# Charging the test for a small cyclic index

Try a bounded right transversal in the presenting group. An empty
answer certifies that the index exceeds the cap. A nonempty answer is
already the list needed for the solvable transport computations.
This avoids a separate group order computation in either branch.
-/

namespace GI.Faithful.Ordinary.Frame.Quartic.Threshold

open GI.Vector.Homogeneous GI.Vector.Homogeneous.Relative GI.Position.Batches
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.FiniteAlgebra.PermutationProgram
open GI.FiniteAlgebra.Dispatch.Cost.Power GI.Tables

set_option exponentiation.threshold 32768

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (l : List N.G)

def representatives (n : ℕ) :=
  transversals N.gens (n^12) N.π N.points N.faithful N.full l

def units (n : ℕ) :=
  transversalUnits N.gens.length (n^12)
    (memberUnits (Fintype.card P) N.points.length l.length)

theorem computed (n : ℕ) :
    Computes N.π (transversal (member N.points l) N.gens (n^12))
      (representatives l n) (units l n) :=
  transversal_spec _ N.π _ _ (Sift.fastMember_correct N.π N.faithful N.points N.full l)
    (member_spec N.π N.points le_rfl l le_rfl) N.gens le_rfl _ le_rfl

theorem empty (h : representatives l n = []) : n^12 < Enumerate.index N l := by
  rw [Enumerate.index_eq]
  apply Nat.lt_of_not_ge
  intro hi
  obtain ⟨x,hx,_⟩ := (transversals_spec N.gens (n^12) N.π N.points N.faithful N.full
    l N.generated hi).2 1
  exact List.not_mem_nil (h ▸ (show x ∈ representatives l n from hx))

theorem complete (h : representatives l n ≠ []) :
    (representatives l n).length ≤ n^12 ∧ Covers (listGroup l) (representatives l n) := by
  let _ := cosetEq (listGroup l) _ (Sift.fastMember_correct N.π N.faithful N.points N.full l)
  dsimp only [representatives,transversals,tails] at h ⊢
  cases he : Bounded.representatives (cosets (listGroup l)) (QuotientGroup.mk 1) N.gens (n^12) with
  | none => exact False.elim (h (by rw [he]; rfl))
  | some rs =>
    obtain ⟨hl,hc⟩ := Bounded.representatives_valid he
    refine ⟨hl,fun g => ?_⟩
    obtain ⟨r,hr,hg⟩ := hc.complete g (N.generated.ge (Subgroup.mem_top _))
    exact ⟨r,hr,(cosets_iff _ _ _).mp hg.symm⟩

omit [DecidableEq P] in
theorem units_le (hn : N.Bounds n) (hl : l.length ≤ n^12) : units l n ≤ n^4096 := by
  let B : Base := ⟨n,hn.large⟩
  let _ : Bound B (Fintype.card P) 6 := ⟨hn.degree⟩
  let _ : Bound B N.points.length 6 := ⟨hn.points⟩
  let _ : Bound B N.gens.length 12 := ⟨hn.gens⟩
  let _ : Bound B l.length 12 := ⟨hl⟩
  let _ : Bound B (n^12) 12 := ⟨le_rfl⟩
  have h := (inferInstance : Bound B (transversalUnits N.gens.length (n^12)
    (memberUnits (Fintype.card P) N.points.length l.length)) _).bound
  exact Size.up (base_two B) h (by decide)

variable (hs : Group.IsSolvable (N.restrict l).action.left.range) (y : N.VectorPair)
    (h : representatives l n ≠ [])

def merge : Dispatch.Result y.solutions 0 (n^12 * ((N.dimension+1)^30)) :=
  let a := Dispatch.Result.gather (listGroup l) (Enumerate.child l hs y) _
    (complete l h).2 (Enumerate.closed y)
  (a.relax (Nat.mul_le_mul_right _ (complete l h).1)).shorten N.π N.points N.faithful N.full

theorem correct : y.Good (merge l hs y h).answer := by
  refine ⟨(merge l hs y h).correct,?_⟩
  exact fun _ hz => Dispatch.Result.short _ N.π N.points N.faithful N.full hz

def charge (n : ℕ) := units l n + Enumerate.checks l hs y (representatives l n)

include h in
theorem priced (hn : N.Bounds n) (hl : l.length ≤ n^12) (hd : d ≤ n) :
    charge l hs y n ≤ n^32768 := by
  have h₂ := (by decide : 2 ≤ 16).trans hn.large
  exact Size.up h₂ (Size.plus h₂ (units_le l hn hl)
    ((Enumerate.checks_bound l hs y hn hl hd _).trans
      (Size.mul (complete l h).1 (le_refl _)))) (by decide)

end GI.Faithful.Ordinary.Frame.Quartic.Threshold
