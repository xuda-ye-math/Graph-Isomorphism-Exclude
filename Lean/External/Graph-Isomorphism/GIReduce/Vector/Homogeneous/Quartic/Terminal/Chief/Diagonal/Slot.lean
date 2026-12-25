module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Transport
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Slots

@[expose] public section

/-!
# Regrouping a single active endomorphism

Interchanging the two copies moves the two actions at position i
to the pair at the same position. All other positions still carry
the identity. Applying this relation twice handles fourth powers.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose.Diagonal

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame
open FourthPower
open scoped TensorProduct

variable {X : Type} [DecidableEq X] [Fintype X] (K : Type) [Field K]
    (V : X → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (i : X)

theorem interchange_slot (a b : End K (V i))
    (z : (⨂[K] j, V j) ⊗[K] (⨂[K] j, V j)) :
    interchange K V V (TensorProduct.map (slot K V i a) (slot K V i b) z) =
      slot K (fun j => V j ⊗[K] V j) i (TensorProduct.map a b) (interchange K V V z) := by
  let e := (interchange K V V).toLinearMap
  let l := e.comp (TensorProduct.map (slot K V i a) (slot K V i b))
  let r := (slot K (fun j => V j ⊗[K] V j) i (TensorProduct.map a b)).comp e
  suffices h : l = r from LinearMap.congr_fun h z
  let d := Basis.piTensorProduct fun j => Module.Free.chooseBasis K (V j)
  apply (d.tensorProduct d).ext
  rintro ⟨x,y⟩
  simp only [l,r,e,d,Basis.tensorProduct_apply,Basis.piTensorProduct_apply,
    LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,TensorProduct.map_tmul,
    slot_pure,interchange_pure]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  simp only [Function.update_of_ne h]

variable [∀ i, Module.Finite K (V i)]

theorem double_slot (t : End K (V i ⊗[K] V i))
    (z : (⨂[K] j, V j) ⊗[K] (⨂[K] j, V j)) :
    interchange K V V (doubleMap (slot K V i) t z) =
      slot K (fun j => V j ⊗[K] V j) i t (interchange K V V z) := by
  obtain ⟨a,rfl⟩ := pairEquiv.surjective t
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,LinearMap.add_apply,map_add,ha,hb,LinearMap.add_apply]
  | tmul a b =>
    rw [pair_apply,double_apply]
    exact interchange_slot K V i a b z

theorem fourth_slot (t : End K (Space K (V i))) (z : Space K (⨂[K] j, V j)) :
    grouped K V (onFourth (slot K V i) t z) =
      slot K (fun j => Space K (V j)) i t (grouped K V z) := by
  let W := fun j => V j ⊗[K] V j
  have d := double_transport (doubleMap (slot K V i)) (slot K W i)
    (interchange K V V) (double_slot K V i) t z
  exact (congrArg (interchange K W W) d).trans (double_slot K W i t _)

end GI.Vector.Coordinates.Decompose.Diagonal

