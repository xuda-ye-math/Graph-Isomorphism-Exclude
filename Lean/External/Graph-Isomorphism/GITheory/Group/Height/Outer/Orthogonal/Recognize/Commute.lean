module

public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Slide
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Shears inside the unipotent kernel

An abelian kernel on a totally singular subspace containing the first
axis is forced into one of two cases. Either the subspace is just the
axis or it is equal to its perpendicular. In the latter case all its
pair shears are present.
-/

namespace GI.Height.OuterBudget.Quad.Recognize

open QuadraticMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {Q : QuadraticForm F V} {A B C : Submodule F V}

variable {G : Subgroup (V ≃ₗ[F] V)} {g a : G} {e u f v : V} {D : Submodule F V}

theorem orth (hd : ∀ x ∈ D, Q x = 0) {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    polar Q x y = 0 := by
  have h := hd _ (D.add_mem hx hy)
  rwa [QuadraticMap.map_add Q,hd _ hx,hd _ hy,zero_add,zero_add] at h

theorem Slide.fixed (h : Slide Q g e u) (hd : ∀ x ∈ D, Q x = 0)
    (he : e ∈ D) (hu : u ∈ perp Q D) {x : V} (hx : x ∈ D) : g.val x = x := by
  rw [h x,orth hd he hx,polar_comm Q u x,mem_perp.mp hu x hx]
  simp

theorem Slide.on_perp (h : Slide Q g e u) (he : e ∈ D) (hv : v ∈ perp Q D) :
    g.val v = v - polar Q u v • e := by
  rw [h v,mem_perp.mp hv e he]
  simp

theorem Slide.in_flag (h : Slide Q g e u) (hd : ∀ x ∈ D, Q x = 0)
    (he : e ∈ D) (hu : u ∈ perp Q D) : g ∈ flag G Q D := by
  change Lowers Q D g
  refine ⟨fun _ hx => h.fixed hd he hu hx,fun x hx => ?_,fun x => ?_⟩
  · rw [h.on_perp he hx,sub_right_comm,sub_self,zero_sub]
    exact D.neg_mem (D.smul_mem _ he)
  have hm : e ∈ perp Q D := mem_perp.mpr fun _ hx => orth hd hx he
  rw [h x,sub_right_comm,add_sub_cancel_left]
  exact (perp Q D).sub_mem ((perp Q D).smul_mem _ hu) ((perp Q D).smul_mem _ hm)

theorem Slide.commute (h : Slide Q g e u) (k : Slide Q a f v) (hd : ∀ x ∈ D, Q x = 0)
    (he : e ∈ D) (hf : f ∈ D) (hu : u ∈ perp Q D) (hv : v ∈ perp Q D)
    (hc : g*a = a*g) (x : V) :
    polar Q u v • (polar Q e x • f - polar Q f x • e) = 0 := by
  have hh : g.val (a.val x) = a.val (g.val x) :=
    congrArg (fun t : G => t.val x) hc
  rw [k x,h x,map_sub,map_add,map_smul,map_smul,map_sub,map_add,map_smul,map_smul,
    h.fixed hd he hu hf,k.fixed hd hf hv he,h.on_perp he hv,k.on_perp hf hu,
    k x,h x,polar_comm Q v u] at hh
  rw [← sub_eq_zero] at hh
  exact Eq.trans (by
    show _ = _
    module) hh

end GI.Height.OuterBudget.Quad.Recognize
