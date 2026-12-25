module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Interchange
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Tensor
public import GIReduce.Bound.Ordinary.TopPrincipal.FourthPower.Tensor

@[expose] public section

/-!
# Regrouping four copies of the indexed tensor product

Naturality holds for permutations together with arbitrary linear
equivalences between moving slots. This retains the representation
on the whole fourth tensor and does not require that pure fourth
powers span it.
-/

noncomputable section

namespace GI.Vector.Coordinates

open Module PiTensorProduct GI.Vector.Affine.Frame
open scoped TensorProduct

variable {X : Type} [Fintype X] (F : Type) [Field F] (V W : X → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

theorem interchange_motion (π : Equiv.Perm X)
    (f : ∀ i, V (π i) ≃ₗ[F] V i) (g : ∀ i, W (π i) ≃ₗ[F] W i) :
    (TensorProduct.congr (permute F V π f) (permute F W π g)).trans (interchange F V W) =
      (interchange F V W).trans (permute F (fun i => V i ⊗[F] W i) π
        (fun i => TensorProduct.congr (f i) (g i))) := by
  let b := Basis.piTensorProduct fun i => Module.Free.chooseBasis F (V i)
  let c := Basis.piTensorProduct fun i => Module.Free.chooseBasis F (W i)
  apply (b.tensorProduct c).ext'
  rintro ⟨x,y⟩
  simp only [b,c,Basis.tensorProduct_apply,Basis.piTensorProduct_apply,
    LinearEquiv.trans_apply,TensorProduct.congr_tmul,permute_tprod,interchange_pure]

theorem interchange_move (π : Equiv.Perm X)
    (f : ∀ i, V (π i) ≃ₗ[F] V i) (g : ∀ i, W (π i) ≃ₗ[F] W i)
    (v : (⨂[F] i, V i) ⊗[F] (⨂[F] i, W i)) :
    interchange F V W (TensorProduct.congr (permute F V π f) (permute F W π g) v) =
      permute F (fun i => V i ⊗[F] W i) π (fun i => TensorProduct.congr (f i) (g i))
        (interchange F V W v) :=
  LinearEquiv.congr_fun (interchange_motion F V W π f g) v

def fourth {U Y : Type} [AddCommGroup U] [Module F U] [AddCommGroup Y] [Module F Y]
    (f : U ≃ₗ[F] Y) : FourthPower.Space F U ≃ₗ[F] FourthPower.Space F Y :=
  TensorProduct.congr (TensorProduct.congr f f) (TensorProduct.congr f f)

def grouped : FourthPower.Space F (⨂[F] i, V i) ≃ₗ[F]
    ⨂[F] i, FourthPower.Space F (V i) :=
  (TensorProduct.congr (interchange F V V) (interchange F V V)).trans
    (interchange F (fun i => V i ⊗[F] V i) (fun i => V i ⊗[F] V i))

theorem grouped_pure (v : ∀ i, V i) :
    grouped F V (FourthPower.tensor F (tprod F v)) =
      tprod F (fun i => FourthPower.tensor F (v i)) := by
  simp only [grouped,FourthPower.tensor,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
    interchange_pure]

theorem grouped_move (π : Equiv.Perm X) (f : ∀ i, V (π i) ≃ₗ[F] V i)
    (v : FourthPower.Space F (⨂[F] i, V i)) :
    grouped F V (fourth F (permute F V π f) v) =
      permute F (fun i => FourthPower.Space F (V i)) π (fun i => fourth F (f i))
        (grouped F V v) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul x y =>
    rw [grouped,fourth,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
      TensorProduct.congr_tmul,interchange_move,interchange_move,LinearEquiv.trans_apply,
      TensorProduct.congr_tmul]
    let U := fun i => V i ⊗[F] V i
    let m := fun i => TensorProduct.congr (f i) (f i)
    simpa only [TensorProduct.congr_tmul] using! interchange_move F U U π m m
      (interchange F V V x ⊗ₜ[F] interchange F V V y)

end GI.Vector.Coordinates
