module

public import GIE.Layers.Bridge

@[expose] public section

/-! # One-letter marks specified by a list of points -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.FiniteAlgebra.Transport GIE.Labels GI.LogSquared
open GI.LogSquared.QuotientChief GIE.Machine
open scoped Classical

variable (q : Gap)

open Equiv
variable {u m : ℕ}

def letter (i : Fin u) : Tuples.Tuple 1 u := ⟨[i],le_rfl⟩

theorem letter_inj : Function.Injective (@letter u) := by
  intro i j h
  simpa [letter] using congrArg Subtype.val h

abbrev points (a : q.R →* Perm (Fin u)) (x : Fin m → Fin u) : Stamp q.R :=
  ⟨u,1,a,(List.finRange m).map fun i => letter (x i)⟩

theorem points_mem (a : q.R →* Perm (Fin u)) (x : Fin m → Fin u) (t : Tuples.Tuple 1 u) :
    t ∈ (q.points a x).Z.toFinset ↔ ∃ i, letter (x i) = t := by
  rw [List.mem_toFinset]
  change t ∈ (List.finRange m).map (fun i => letter (x i)) ↔ _
  simp

theorem points_fixed (a : q.R →* Perm (Fin u)) (x : Fin m → Fin u) (g : q.R) :
    (q.points a x).shift g (q.points a x).Z.toFinset = (q.points a x).Z.toFinset ↔
      ∀ i, ∃ j, (a g)⁻¹ (x i) = x j := by
  constructor
  · intro h i
    have t : letter ((a g)⁻¹ (x i)) ∈ (q.points a x).shift g (q.points a x).Z.toFinset :=
      Finset.mem_map.mpr ⟨letter (x i),(q.points_mem a x _).mpr ⟨i,rfl⟩,rfl⟩
    rw [h] at t
    obtain ⟨j,e⟩ := (q.points_mem a x _).mp t
    exact ⟨j,letter_inj e.symm⟩
  · intro h
    apply Finset.eq_of_subset_of_card_le _ (by rw [Stamp.shift,Finset.card_map])
    intro t ht
    obtain ⟨v,u,rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨i,rfl⟩ := (q.points_mem a x _).mp u
    obtain ⟨j,e⟩ := h i
    exact (q.points_mem a x _).mpr ⟨j,congrArg letter e.symm⟩

def certify (a : q.R →* Perm (Fin u)) (x : Fin m → Fin u)
    (h : ∀ g ∈ q.P, ∀ i, ∃ j, a g (x i) = x j)
    (t : ∃ g : q.R, ∃ i, ∀ j, a g (x i) ≠ x j) : Certificate q where
  mark := q.points a x
  fixed g v := (q.points_fixed a x g).mpr (by rw [← map_inv]; exact h _ (q.P.inv_mem v))
  moved := by
    obtain ⟨g,i,e⟩ := t
    refine ⟨g⁻¹,fun m => ?_⟩
    obtain ⟨j,u⟩ := (q.points_fixed a x _).mp m i
    exact e j (by simpa only [map_inv,inv_inv] using u)

def pairAction (a d : q.R →* Perm (Fin u)) : q.R →* Perm (Fin (u*u)) where
  toFun g := finProdFinEquiv.permCongr ((a g).prodCongr (d g))
  map_one' := by
    ext y
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective y
    simp [permCongr_apply]
  map_mul' g h := by
    ext y
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective y
    simp [permCongr_apply]

theorem pair_at (a d : q.R →* Perm (Fin u)) (g : q.R) (i j : Fin u) :
    q.pairAction a d g (finProdFinEquiv (i,j)) =
      finProdFinEquiv (a g i,d g j) := by
  simp [pairAction,permCongr_apply]

def diagonal (a d : q.R →* Perm (Fin u)) (h : ∀ g ∈ q.P, a g = d g)
    (t : ∃ g, a g ≠ d g) : Certificate q :=
  q.certify (q.pairAction a d) (fun i => finProdFinEquiv (i,i))
    (fun g v i => ⟨d g i,by rw [pair_at,h g v]⟩) (by
      obtain ⟨g,e⟩ := t
      obtain ⟨i,r⟩ := Function.ne_iff.mp (show ⇑(a g) ≠ ⇑(d g) from
        fun c => e (Equiv.ext (congrFun c)))
      refine ⟨g,i,fun j z => r ?_⟩
      rw [pair_at] at z
      obtain ⟨w,v⟩ := Prod.mk.inj (finProdFinEquiv.injective z)
      exact w.trans v.symm)

end GIE.Descent.Gap
