module

public import GIReduce.Vector.Affine.Entries.Even

@[expose] public section

/-!
# Choosing at most two alternating cosets

An odd image exists exactly when one of the given generators has odd
image. The search returns a list of length one or two, even without
materializing the symmetric group.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

open Equiv Tables.Label.Decode
variable {w} [DecidableEq P] {i : w.Index}

namespace Natural

variable (t : w.Natural i)

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

def odd : Option (w.labels.stabilizer i) :=
  (w.localGens i).find? fun g => decide (Perm.sign ((t.chart hs hn).map g) ≠ 1)

theorem odd_none (h : t.odd hs hn = none) (g : w.labels.stabilizer i) :
    (t.chart hs hn).map g ∈ alternatingGroup (Fin (t.chart hs hn).n) := by
  have hl : listGroup (w.localGens i) ≤ (Alt t.n).comap (t.chart hs hn).map := by
    rw [listGroup,closure_le]
    intro a ha
    apply Perm.mem_alternatingGroup.mpr
    exact of_not_not fun hc => List.find?_eq_none.mp h a ha (decide_eq_true hc)
  rw [w.localGens_eq] at hl
  exact hl (Subgroup.mem_top g)

def slices : List (w.labels.stabilizer i) := 1 :: (t.odd hs hn).toList

theorem slices_length : (t.slices hs hn).length ≤ 2 := by
  unfold slices
  cases t.odd hs hn <;> simp

theorem slices_cover (g : w.labels.stabilizer i) :
    ∃ r ∈ t.slices hs hn, (t.chart hs hn).map (g*r⁻¹) ∈ alternatingGroup (Fin (t.chart hs hn).n) := by
  by_cases he : (t.chart hs hn).map g ∈ alternatingGroup (Fin (t.chart hs hn).n)
  · exact ⟨1,List.mem_cons_self,by simpa using he⟩
  cases hr : t.odd hs hn with
  | none => exact False.elim (he (t.odd_none hs hn hr g))
  | some r =>
    have ho : (t.chart hs hn).map r ∉ alternatingGroup (Fin (t.chart hs hn).n) := by
      have ht := List.find?_some hr
      rw [Perm.mem_alternatingGroup]
      exact of_decide_eq_true ht
    refine ⟨r,by simp [slices,hr],?_⟩
    rw [Perm.mem_alternatingGroup] at he ho ⊢
    rw [map_mul,map_inv,map_mul,map_inv,(Int.units_eq_one_or _).resolve_left he,
      (Int.units_eq_one_or _).resolve_left ho,mul_inv_cancel]

theorem decomposition (g : w.labels.stabilizer i) :
    ∃ r ∈ t.slices hs hn, ∃ a : Alt t.n,
      (t.chart hs hn).map (t.liftEven hs hn a * r) = (t.chart hs hn).map g := by
  obtain ⟨r,hr,ha⟩ := t.slices_cover hs hn g
  refine ⟨r,hr,⟨_,ha⟩,?_⟩
  rw [map_mul,t.even_image]
  exact (congrArg (· * (t.chart hs hn).map r) (map_mul _ _ _)).trans
    (by rw [map_inv,inv_mul_cancel_right])

end Natural
end GI.Vector.Affine.Job.Seed
