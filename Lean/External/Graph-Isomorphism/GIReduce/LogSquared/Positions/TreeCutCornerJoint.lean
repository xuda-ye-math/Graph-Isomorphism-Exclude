module

public import GIReduce.LogSquared.Positions.TreeCutCornerFrame

@[expose] public section

/-!
# Simultaneous adaptation of all simple factors to the same ideal
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]

structure RingChart (F : Type) [Field F] (I : Ideal A) where
  n : ℕ
  b : Fin n → RingFrame F
  π : A →+* ∀ i, frameEnd (b i)
  onto : Function.Surjective π
  kernel : RingHom.ker π = Ring.jacobson A
  corner : ∀ i, Ideal.map (componentMap π i) I = frameIdeal (b i)

theorem ring_chart (F : Type) [Field F] [Finite F] [Algebra F A] [Module.Finite F A]
    (I : Ideal A) : Nonempty (RingChart F I) := by
  obtain ⟨n,E,d,hE,hF,hfin,hd,⟨a⟩,_⟩ := quotient_blocks F A
  let q := Ideal.Quotient.mk (Ring.jacobson A)
  let t := a.toRingEquiv.toRingHom.comp q
  have adapt (i : Fin n) := frame_one F (E i) (d i) (I.map (componentMap t i))
  choose b f hf using adapt
  let e := a.toRingEquiv.trans (RingEquiv.piCongrRight f)
  refine ⟨⟨n,b,e.toRingHom.comp q,e.surjective.comp Ideal.Quotient.mk_surjective,?_,?_⟩⟩
  · exact (RingHom.ker_comp_of_injective q (f := e.toRingHom) e.injective).trans Ideal.mk_ker
  intro i
  have hi := hf i
  rw [Ideal.map_map] at hi
  exact hi

end Cut

end Mixed
end GI.LogSquared.Positions
end

