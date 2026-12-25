module

public import GIReduce.Auxiliary.Common.Coordinates

@[expose] public section

/-!
# Linear preimages from spanning rows

Read the residual coordinates of each image after reduction modulo
the target rows. This also works with redundant source coordinates.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Fiber

variable {W : Type*} [AddCommGroup W] [Module F W]
  [DecidableEq F] (a : Coordinates F V) (b : Coordinates F W) (f : V →ₗ[F] W)
  (rs : List W)

def tests : List (V → F) :=
  b.tests.map fun (t : W →ₗ[F] F) => ⇑(t.comp ((reduceRows rs b.tests).comp f))

def rows := kernelRows a.gens (tests b f rs)

theorem length : (rows a b f rs).length = a.gens.length := kernelRows_length _ _

theorem test_iff (z : V) :
    (∀ h ∈ tests b f rs, h z = 0) ↔ f z ∈ rowSpan F rs := by
  rw [← Transport.reduceRows_iff b]
  constructor
  · intro h
    exact b.separates _ (fun t ht => h _ (List.mem_map_of_mem ht))
  · intro h l hl
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hl
    exact (congrArg t h).trans (map_zero t)

variable (xs : List V)

def slice := kernelRows xs (tests b f rs)

theorem slice_span : rowSpan F (slice b f rs xs) = rowSpan F xs ⊓ (rowSpan F rs).comap f := by
  have h (l : V → F) (hl : l ∈ tests b f rs) : LinearOnSpace ⊤ l := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hl
    exact linearOnSpace_of_linearMap _ _
  ext z
  rw [slice,kernelRows_correct h le_top,Submodule.mem_inf,test_iff,Submodule.mem_comap]

theorem span : rowSpan F (rows a b f rs) = (rowSpan F rs).comap f := by
  change rowSpan F (slice b f rs a.gens) = _
  rw [slice_span,a.spans,top_inf_eq]

end Fiber

end GI.Auxiliary.Common
