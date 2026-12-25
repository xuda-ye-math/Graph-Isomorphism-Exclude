module

public import GITheory.LogSquared.Classical.PolarCross

@[expose] public section

/-!
# Three hyperbolic pairs and the complementary isometry group
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}
variable {V : Type u} [AddCommGroup V] [Module F V] {R : QuadraticForm F V}

structure Frame (Q : QuadraticForm F W) (R : QuadraticForm F V) where
  x : Plane Q
  y : Plane Q
  z : Plane Q
  xy : y.u ∈ x.rest
  yx : x.v ∈ y.rest
  xz : z.u ∈ x.rest
  zx : x.u ∈ z.rest
  yz : z.v ∈ y.rest
  zy : y.u ∈ z.rest
  i : V →ₗ[F] W
  value : ∀ v, Q (i v) = R v
  px : ∀ v, i v ∈ x.rest
  py : ∀ v, i v ∈ y.rest
  pz : ∀ v, i v ∈ z.rest
  H : omegaGroup R →* omegaGroup Q
  action : ∀ h v, (H h).val (i v) = i (h.val v)
  fixed : ∀ h, (H h).val x.u = x.u ∧ (H h).val x.v = x.v ∧
    (H h).val y.u = y.u ∧ (H h).val z.u = z.u ∧ (H h).val z.v = z.v

namespace Frame
variable (A : Frame Q R) [Finite F] [Finite W]
    (hq : Q.polarBilin.Nondegenerate) (hd : 7 ≤ Module.finrank F W)
noncomputable section

def X (v : V) := slide A.x hq hd ⟨A.i v,A.px v⟩
def Y (v : V) := slide A.y hq hd ⟨A.i v,A.py v⟩
def Z (t : F) := slide A.x hq hd ⟨t • A.y.u,A.x.rest.smul_mem t A.xy⟩
def spare (t : F) := slide A.x hq hd ⟨t • A.z.u,A.x.rest.smul_mem t A.xz⟩
def g := slide A.y hq hd ⟨-A.x.v,A.y.rest.neg_mem A.yx⟩
def s := slide A.y hq hd ⟨-A.z.v,A.y.rest.neg_mem A.yz⟩

theorem rowX (v : V) : IsRow Q A.x.u (A.i v) (A.X hq hd v) :=
  isRow_slide A.x hq hd ⟨_,A.px v⟩
theorem rowY (v : V) : IsRow Q A.y.u (A.i v) (A.Y hq hd v) :=
  isRow_slide A.y hq hd ⟨_,A.py v⟩
theorem rowZ (t : F) : IsRow Q A.x.u (t • A.y.u) (A.Z hq hd t) :=
  isRow_slide A.x hq hd ⟨_,A.x.rest.smul_mem t A.xy⟩
theorem rowR (t : F) : IsRow Q A.x.u (t • A.z.u) (A.spare hq hd t) :=
  isRow_slide A.x hq hd ⟨_,A.x.rest.smul_mem t A.xz⟩
theorem rowG : IsRow Q A.y.u (-A.x.v) (A.g hq hd) :=
  isRow_slide A.y hq hd ⟨_,A.y.rest.neg_mem A.yx⟩
theorem rowS : IsRow Q A.y.u (-A.z.v) (A.s hq hd) :=
  isRow_slide A.y hq hd ⟨_,A.y.rest.neg_mem A.yz⟩

end
end Frame

end GI.LogSquared.Classical.Polar
