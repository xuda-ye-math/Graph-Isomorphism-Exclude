module

public import GIE.Layers.Duplicate
public import GIMachine.First.Affine.Chart.Seed.Stages

@[expose] public section

/-! # Local tests by capped orbits of ordered tuples -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.FiniteAlgebra.Transport GIE.Labels GI.LogSquared
open GI.LogSquared.QuotientChief GIE.Machine
open scoped Classical

open GI.RAM.First.Affine.Chart Equiv
open GIE.Tuples (Tuple rename)

variable {q : Gap} {u k : ℕ}

structure Probe (q : Gap) where
  u : ℕ
  k : ℕ
  a : q.R →* Perm (Fin u)
  x : Tuple k u
  cap : ℕ

namespace Probe

variable (r : Probe q)

def action : RightAction q.R (Tuple r.k r.u) where
  act x g := rename (r.a g)⁻¹ x
  act_one x := by apply Subtype.ext; simp [rename]
  act_mul x g h := by apply Subtype.ext; simp [rename,Function.comp_def]

def reps := Seed.limited r.action r.x q.target r.cap r.cap

def orbit := r.reps.map (r.action.act r.x)

abbrev stamp : Stamp q.R := ⟨r.u,r.k,r.a,r.orbit⟩

def short := (Sift.stages r.action r.x q.target r.cap).length ≤ r.cap

theorem orbit_exact (h : r.short) (t : Tuple r.k r.u) :
    t ∈ r.orbit ↔ ∃ g ∈ q.P, r.action.act r.x g = t := by
  rw [orbit,reps,Seed.limited_eq _ _ _ _ _ h,List.mem_map]
  constructor
  · rintro ⟨z,m,rfl⟩
    exact ⟨z,Sift.stages_inside _ _ _ _ _ m,rfl⟩
  · rintro ⟨g,m,rfl⟩
    apply (Sift.mem_reached _ _ _).mp
    by_contra p
    have a := Sift.strict_growth r.action r.x q.target m r.cap p
    rw [Sift.reached_card] at a
    exact a.not_ge h

theorem small (s : Finset (Tuple r.k r.u)) (b : s.card ≤ r.cap)
    (h : ∀ g ∈ q.P, rename (r.a g) r.x ∈ s) : r.short := by
  rw [short,← Sift.reached_card]
  refine (Finset.card_le_card ?_).trans b
  intro t m
  obtain ⟨v,w,rfl⟩ := (Sift.mem_reached _ _ _).mp m
  have e := h v⁻¹ (q.P.inv_mem (Sift.stages_inside _ _ _ _ _ w))
  rw [map_inv] at e
  exact e

theorem fixed (g : q.R) (hg : g ∈ q.P) :
    r.stamp.shift g r.stamp.Z.toFinset = r.stamp.Z.toFinset := by
  apply Finset.eq_of_subset_of_card_le _ (by rw [Stamp.shift,Finset.card_map])
  intro t m
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp m
  rw [List.mem_toFinset] at hx ⊢
  change x ∈ r.orbit at hx
  change r.action.act x g ∈ r.orbit
  by_cases e : r.short
  · obtain ⟨y,hy,rfl⟩ := (r.orbit_exact e _).mp hx
    exact (r.orbit_exact e _).mpr ⟨y*g,q.P.mul_mem hy hg,r.action.act_mul ..⟩
  · have b : r.cap < (Sift.stages r.action r.x q.target r.cap).length := lt_of_not_ge e
    simp [orbit,reps,Seed.limited,Seed.trim,b] at hx

def success := ∃ g : q.R, r.stamp.shift g r.stamp.Z.toFinset ≠ r.stamp.Z.toFinset

def result (h : r.success) : Certificate q := ⟨r.stamp,r.fixed,h⟩

theorem complete (h : r.short) (d : ∃ z, ∀ p ∈ q.P, rename (r.a z) r.x ≠ rename (r.a p) r.x) :
    r.success := by
  obtain ⟨z,w⟩ := d
  refine ⟨z⁻¹,fun e => ?_⟩
  have m : r.x ∈ r.orbit := (r.orbit_exact h _).mpr ⟨1,q.P.one_mem,r.action.act_one r.x⟩
  have b : rename (r.a z⁻¹)⁻¹ r.x ∈ r.stamp.Z.toFinset := by
    rw [← e]
    exact Finset.mem_map.mpr ⟨r.x,List.mem_toFinset.mpr m,rfl⟩
  rw [List.mem_toFinset,map_inv,inv_inv] at b
  obtain ⟨p,v,t⟩ := (r.orbit_exact h _).mp b
  exact w p⁻¹ (q.P.inv_mem v) (by rw [map_inv]; exact t.symm)

end Probe

end GIE.Descent.Gap
