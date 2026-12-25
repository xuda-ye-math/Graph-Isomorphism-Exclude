module

public import GITheory.LogSquared.Classical.Hyperplane

@[expose] public section

/-!
# Rational subspaces indexed by hyperplanes

The cell for f consists of vectors fixed by ker f with vanishing
line sum in a transverse direction. Any direction with value one
gives the same sum on the fixed space.
-/

namespace GI.LogSquared.Classical
open Multiplicative

variable {p : ℕ} [Fact p.Prime] {U V K : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [Field K] [AddCommGroup V] [Module K V]
    (ρ : Multiplicative U →* (V ≃ₗ[K] V))

def line (v : U) : V →ₗ[K] V where
  toFun := avg ρ p v
  map_add' x y := by simp [avg,act,Finset.sum_add_distrib]
  map_smul' a x := by simp [avg,act,Finset.smul_sum]

variable (f : U →ₗ[ZMod p] ZMod p)

def cell : Submodule K V where
  carrier := {x | (∀ u, f u = 0 → act ρ u x = x) ∧ ∀ v, f v = 1 → line ρ (p := p) v x = 0}
  zero_mem' := by simp [act]
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨fun u hu => (map_add (ρ (ofAdd u)) x y).trans
      (congrArg₂ (· + ·) (hx u hu) (hy u hu)),fun v hv => by rw [map_add,hx' v hv,hy' v hv,add_zero]⟩
  smul_mem' := by
    rintro a x ⟨hx,hx'⟩
    exact ⟨fun u hu => (map_smul (ρ (ofAdd u)) a x).trans (congrArg (a • ·) (hx u hu)),
      fun v hv => by rw [map_smul,hx' v hv,smul_zero]⟩

theorem mem {g : U} {x : V} (hg : f g = 1)
    (hx : ∀ u, f u = 0 → act ρ u x = x) (hs : avg ρ p g x = 0) : x ∈ cell ρ f := by
  refine ⟨hx,fun v hv => ?_⟩
  change avg ρ p v x = 0
  refine Eq.trans ?_ hs
  apply Finset.sum_congr rfl
  intro i _
  have h := hx (i • v - i • g) (by rw [map_sub,map_smul,map_smul,hv,hg,sub_self])
  calc
    _ = act ρ (i • g + (i • v - i • g)) x := by rw [add_sub_cancel]
    _ = _ := by rw [add,h]

theorem exists_cell [Fintype U] (hp : (p : K) ≠ 0) {g : U} {x : V} (hx : act ρ g x ≠ x) :
    ∃ f : U →ₗ[ZMod p] ZMod p, f g = 1 ∧ cell ρ f ≠ ⊥ := by
  obtain ⟨l,y,hl,hy,hs,he⟩ := hyperplane ρ hp hx
  refine ⟨l,hl,fun h => hy ?_⟩
  simpa [h] using mem ρ l hl (fun u hu => (he u).mpr hu) hs

theorem stable (v : U) {x : V} (hx : x ∈ cell ρ f) :
    line ρ (p := p) v x ∈ cell ρ f := by
  constructor
  · intro u hu
    change act ρ u (avg ρ p v x) = _
    rw [commute,hx.1 u hu]
    rfl
  · intro u hu
    change avg ρ p u (avg ρ p v x) = 0
    rw [swap]
    have h : avg ρ p u x = 0 := hx.2 u hu
    rw [h]
    simp [avg,act]

theorem scaled {v : U} (hv : f v = 0) {x : V} (hx : x ∈ cell ρ f) :
    line ρ (p := p) v x = (p : K) • x := by
  have h (i : ZMod p) : act ρ (i • v) x = x := hx.1 _ (by rw [map_smul,hv,smul_zero])
  change avg ρ p v x = _
  simp [avg,h,ZMod.card,Nat.cast_smul_eq_nsmul]

end GI.LogSquared.Classical
