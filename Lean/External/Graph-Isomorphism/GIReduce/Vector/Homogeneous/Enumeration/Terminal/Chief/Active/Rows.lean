module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Active.Partial

@[expose] public section

/-!
# Computing a right identity for the quotient maps

First impose product equalities on the ambient list. The resulting
subspace consists of maps killing the canonical kernel. The desired
projection is a right identity of this subspace, so it is found by one
more system using the same list of matrix probes.
-/

namespace GI.FiniteAlgebra.Partial

variable {F A : Type} [Field F] [Ring A] [Algebra F A] [DecidableEq F]
    (c : Coordinates F A) (b L J : List A)

def relation (x y : A) : A →ₗ[F] A := LinearMap.mulRight F (x * y - y * x)

def rightTests : List (A →ₗ[F] F) :=
  L.flatMap fun x => L.flatMap fun y => c.tests.map fun t => t.comp (relation x y)

def equalizer : List A :=
  kernelRows b ((rightTests c L).map fun (t : A →ₗ[F] F) => ⇑t)

theorem equalizer_spec (q : A) :
    q ∈ rowSpan F (equalizer c b L) ↔ q ∈ rowSpan F b ∧
        ∀ x ∈ L, ∀ y ∈ L, q * x * y = q * y * x := by
  have h (f : A → F) (hf : f ∈ (rightTests c L).map fun (t : A →ₗ[F] F) => ⇑t) :
      LinearOnSpace ⊤ f := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hf
    exact linearOnSpace_of_linearMap _ _
  rw [equalizer,kernelRows_correct h le_top]
  refine and_congr_right fun _ => ?_
  have he (x y : A) : relation (F := F) x y q = q * x * y - q * y * x := by
    change q * (x * y - y * x) = _
    rw [mul_sub,← mul_assoc,← mul_assoc]
  constructor
  · intro ha x hx y hy
    apply sub_eq_zero.mp
    rw [← he]
    apply c.separates
    intro t ht
    exact ha _ (List.mem_map.mpr ⟨t.comp (relation x y),
      List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,List.mem_map_of_mem ht⟩⟩,rfl⟩)
  intro ha f hf
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
  obtain ⟨x,hx,hxt⟩ := List.mem_flatMap.mp ht
  obtain ⟨y,hy,hyt⟩ := List.mem_flatMap.mp hxt
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hyt
  rw [LinearMap.comp_apply,he,ha _ hx _ hy,sub_self,map_zero]

def leftTests : List (A →ₗ[F] F) :=
  J.flatMap fun x => c.tests.map fun t => t.comp (LinearMap.mulLeft F x)

def projector : A := pick J (leftTests c J) 1

theorem projector_spec (h : ∃ q ∈ rowSpan F J, ∀ x ∈ rowSpan F J, x * q = x) :
    projector c J ∈ rowSpan F J ∧ ∀ x ∈ rowSpan F J, x * projector c J = x := by
  have ex : ∃ q ∈ rowSpan F J, ∀ t ∈ leftTests c J, t q = t 1 := by
    obtain ⟨q,hq,he⟩ := h
    refine ⟨q,hq,fun t ht => ?_⟩
    obtain ⟨x,hx,hxt⟩ := List.mem_flatMap.mp ht
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hxt
    change r (x * q) = r (x * 1)
    rw [he _ (row_mem hx),mul_one]
  obtain ⟨hp,he⟩ := pick_spec J (leftTests c J) 1 ex
  refine ⟨hp,?_⟩
  suffices hle : rowSpan F J ≤ (LinearMap.mulRight F (projector c J - 1)).ker by
    intro x hx
    have hz : x * (projector c J - 1) = 0 := hle hx
    rwa [mul_sub,mul_one,sub_eq_zero] at hz
  apply Submodule.span_le.mpr
  intro x hx
  change x * (projector c J - 1) = 0
  rw [mul_sub]
  apply c.separates
  intro t ht
  rw [map_sub,sub_eq_zero]
  exact he (t.comp (LinearMap.mulLeft F x))
    (List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem ht⟩)

end GI.FiniteAlgebra.Partial
