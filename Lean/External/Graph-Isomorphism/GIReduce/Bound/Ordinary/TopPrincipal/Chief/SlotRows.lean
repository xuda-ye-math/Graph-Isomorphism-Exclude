module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Scalars
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Native
public import GIReduce.Vector.Affine.Principal.LayerRows

@[expose] public section

/-!
# Native slot algebras inside the original prime-field endomorphisms

The layer calculation already adjoins every scalar in the commutant.
Consequently it computes the restriction of the full native algebra.
The relative centralizer is another prime-field kernel calculation.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

private theorem scalars_in_layer (i : Fin (C.n+1)) (a : N.powerBase.K) :
    (algebraMap N.powerBase.K (End N.powerBase.K N.V) a).restrictScalars (ZMod p) ∈
      N.action.layerAlgebra (C.level i).group := by
  obtain ⟨b,rfl⟩ := C.scalars.surjective a
  have h : (algebraMap N.powerBase.K (End N.powerBase.K N.V) (C.scalars b)).restrictScalars
      (ZMod p) = b.val := by
    ext v
    exact C.scalars_apply b v
  rw [h]
  apply N.action.layer_contains
  rw [← N.action.commutant_eq N.opBasis]
  exact b.property

theorem native_restrict (i : Fin (C.n+1)) (T : End N.powerBase.K N.V) (ht : T ∈ C.native i) :
    T.restrictScalars (ZMod p) ∈ N.action.layerAlgebra (C.level i).group := by
  unfold native at ht
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    exact N.action.layer_mem u.property
  | algebraMap a => exact C.scalars_in_layer i a
  | add x y _ _ hx hy => exact (N.action.layerAlgebra _).add_mem hx hy
  | mul x y _ _ hx hy => exact (N.action.layerAlgebra _).mul_mem hx hy

theorem layer_lift (i : Fin (C.n+1)) (A : End (ZMod p) N.V)
    (ha : A ∈ N.action.layerAlgebra (C.level i).group) :
    ∃ T ∈ C.native i, T.restrictScalars (ZMod p) = A := by
  unfold LinearRight.layerAlgebra at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨u,rfl⟩
    · have hm : x ∈ N.action.commutant N.opBasis := by
        rw [N.action.commutant_eq]
        exact hx
      refine ⟨_,(C.native i).algebraMap_mem (C.scalars ⟨x,hm⟩),?_⟩
      exact LinearMap.ext (C.scalars_apply _)
    · exact ⟨_,Algebra.subset_adjoin ⟨u,rfl⟩,rfl⟩
  | algebraMap a =>
    refine ⟨_,(C.native i).algebraMap_mem (algebraMap (ZMod p) N.powerBase.K a),?_⟩
    exact LinearMap.ext (fun v => IsScalarTower.algebraMap_smul N.powerBase.K a v)
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    exact ⟨_,(C.native i).add_mem hu hv,rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    exact ⟨_,(C.native i).mul_mem hu hv,rfl⟩

def slotRows (i : Fin C.n) :=
  Matrix.central N.coords.endomorphisms (N.layerRows (C.level i.succ).gens)
    (N.layerRows (C.level i.castSucc).gens)

theorem slotRows_iff (i : Fin C.n) (A : End (ZMod p) N.V) :
    A ∈ rowSpan (ZMod p) (C.slotRows i) ↔
      ∃ T ∈ (C.nativeMap i).range, T.restrictScalars (ZMod p) = A := by
  rw [slotRows,Matrix.central_iff,N.layerRows_span,N.layerRows_span,
    (C.level i.succ).generated,(C.level i.castSucc).generated,C.native_range]
  constructor
  · rintro ⟨ha,hc⟩
    obtain ⟨T,ht,rfl⟩ := C.layer_lift _ _ ha
    refine ⟨T,⟨ht,(Subalgebra.mem_centralizer_iff _).mpr ?_⟩,rfl⟩
    intro S hs
    exact LinearMap.ext fun v => LinearMap.congr_fun (hc _ (C.native_restrict _ _ hs)) v
  · rintro ⟨T,⟨ht,hc⟩,rfl⟩
    refine ⟨C.native_restrict _ _ ht,?_⟩
    intro B hb
    obtain ⟨S,hs,rfl⟩ := C.layer_lift _ _ hb
    exact LinearMap.ext fun v => LinearMap.congr_fun
      ((Subalgebra.mem_centralizer_iff _).mp hc S hs) v

end GI.Vector.Affine.Frame.Chief
