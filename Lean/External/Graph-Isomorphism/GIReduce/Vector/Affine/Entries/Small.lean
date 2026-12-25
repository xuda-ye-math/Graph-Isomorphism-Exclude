module

public import GIReduce.Vector.Affine.Entries.Cell
public import GITheory.Group.Classification.Size
public import GITheory.Group.Simple.Alternating.Natural

@[expose] public section

/-!
# Deciding the small-image branch by a truncated orbit

The table uses a single orbit search per source label, shared between
all destinations. Under the explicit automorphism-size hypothesis for
exceptional factors, overflow certifies a natural alternating section
of degree between nine and the composition bound.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

variable [DecidableEq P] (i : w.Index)

def Large : Prop := ∃ n : ℕ, 9 ≤ n ∧ n ≤ d ∧ Nonempty (w.image i ≃* alternatingGroup (Fin n))

def cap (d a : ℕ) := (Scales.mk d).P ^ max 33 a

omit [DecidableEq P] in
theorem overflow_large {a : ℕ} (h : Simple.ExceptionalAut.{0} d a)
    (ht : cap d a < Nat.card (MulAut (w.image i))) : w.Large i := by
  obtain ⟨n,hn,hd,⟨e⟩⟩ := (h.dichotomy (w.embeds_image i)).resolve_left (not_le_of_gt ht)
  refine ⟨n,?_,hd,⟨e⟩⟩
  by_contra! hsmall
  apply ht.not_ge
  rw [Nat.card_congr (MulAut.congr e).toEquiv]
  have hb : 7 ≤ Nat.card (Fin n) := by rwa [Nat.card_fin]
  refine (Nat.card_le_card_of_surjective _ (Alternating.conjugation_bijective hb).surjective).trans ?_
  rw [Nat.card_perm,Nat.card_fin]
  apply (Nat.factorial_le (show n ≤ 8 by omega)).trans
  exact (show Nat.factorial 8 ≤ 2 ^ 33 by decide).trans
    ((Nat.pow_le_pow_left (Scales.mk d).two_le_P _).trans
      (Nat.pow_le_pow_right (Scales.mk d).P_pos (le_max_left _ _)))

def small (a : ℕ) : Option (List (w.labels.stabilizer i)) :=
  letI := w.componentEq i
  Tables.Bounded.representatives (w.localAction i) 0 (w.localGens i) (cap d a)

theorem large {a : ℕ} (h : Simple.ExceptionalAut.{0} d a)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) (ht : w.small i a = none) :
    w.Large i := by
  let _ := w.componentEq i
  exact w.overflow_large i h ((Orbit.overflow _ _ _ ht).trans_le (w.local_bound i hs hn))

variable {a : ℕ} {R : List (w.labels.stabilizer i)} (hr : w.small i a = some R)

include hr in
theorem small_bound : R.length ≤ cap d a := by
  let _ := w.componentEq i
  exact (Tables.Bounded.representatives_valid hr).1

def smallRow (j : w.Index) (hr : w.small i a = some R) : w.Cell i j := by
  letI := w.componentEq i
  exact w.cell i j (Orbit.read _ _ _ R (w.aim i j))
    (Orbit.read_exact _ _ _ _ _ (w.localGens_eq i) (Tables.Bounded.representatives_valid hr).2)

end GI.Vector.Affine.Job.Seed
