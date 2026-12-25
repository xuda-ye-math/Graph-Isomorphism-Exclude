module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Projectors
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Sections

@[expose] public section

/-!
# Complementary projectors of the joined fourth power

A moving position uses the identity and a stationary position uses
its diagonal matrix unit. The tensor product in these coordinates is
the projector onto a single label in the original fourth power.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decomposition.Scheme

open GI.FiniteAlgebra Module
open scoped TensorProduct

variable {F U G : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {ρ : LinearRight F G U} {D : Decomposition ρ} (S : D.Scheme)
    (u : ∀ a i, S.Slot a i →ₗ[F] D.V i)
    (a b : S.family.I)

def insertLabel : S.family.W a →ₗ[F] U :=
  D.e.symm.toLinearMap.comp (PiTensorProduct.map (u a))

theorem insert_pure (v : ∀ i, S.Slot a i) :
    S.family.q b (S.insertLabel u a (PiTensorProduct.tprod F v)) =
      PiTensorProduct.tprod F (fun i => (S.pieces i).q (b i) (u a i (v i))) := by
  change Pieces.project S.pieces b
    (D.e (D.e.symm (PiTensorProduct.map (u a) (PiTensorProduct.tprod F v)))) = _
  rw [LinearEquiv.apply_symm_apply,PiTensorProduct.map_tprod,Pieces.project_pure]

def splitSections
    (on : ∀ a i v, (S.pieces i).q (a i) (u a i v) = v)
    (off : ∀ a b : S.family.I, ∀ i, b i ≠ a i → ∀ v, (S.pieces i).q (b i) (u a i v) = 0) :
    S.family.Sections where
  inc := S.insertLabel u
  same i w := by
    induction w using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [map_smul,map_smul,insert_pure]
      simp only [on]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  other i j h w := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    induction w using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      have hz : PiTensorProduct.tprod F (fun x =>
          (S.pieces x).q (j x) (u i x (v x))) = 0 :=
        (PiTensorProduct.tprod F).map_coord_zero k (off i j k hk _)
      rw [map_smul,map_smul,insert_pure,hz,smul_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]

theorem insert_eq (v : U) :
    D.e (S.insertLabel u a (S.family.q a v)) =
      PiTensorProduct.map (fun i => (u a i).comp ((S.pieces i).q (a i))) (D.e v) := by
  change D.e (D.e.symm (PiTensorProduct.map (u a)
    (Pieces.project S.pieces a (D.e v)))) = _
  rw [LinearEquiv.apply_symm_apply]
  unfold Pieces.project
  rw [PiTensorProduct.map_comp]
  rfl

end GI.Vector.Coordinates.Decomposition.Scheme

namespace GI.Vector.Coordinates.Join.Quartic

open GI.FiniteAlgebra Module GI.Vector.Affine.Frame
open scoped TensorProduct

variable {F G U X J : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {ρ : LinearRight F G U} {π : G →* Equiv.Perm X}
    (S : Decompose.System ρ (extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))
    (a b : Label S L)

private theorem coord_self {I M : Type} [AddCommGroup M] [Module F M]
    (z : Basis I F M) (i : I) (v : F) : z.coord i (v • z i) = v := by
  simp [Basis.coord_apply]

private theorem coord_diff {I M : Type} [AddCommGroup M] [Module F M]
    (z : Basis I F M) (i j : I) (h : j ≠ i) (v : F) : z.coord j (v • z i) = 0 := by
  simp [Basis.coord_apply,h.symm]

theorem line_same (i : X ⊕ J) (v : (parts S L i).W (a i)) :
    (parts S L i).q (a i) (includeLine S L a i v) = v := by
  cases i with
  | inl _ => rfl
  | inr j =>
    exact coord_self (L j).b (a (.inr j)) v

theorem line_other (i : X ⊕ J) (h : b i ≠ a i) (v : (parts S L i).W (a i)) :
    (parts S L i).q (b i) (includeLine S L a i v) = 0 := by
  cases i with
  | inl _ => exact (h (Subsingleton.elim (α := Unit) _ _)).elim
  | inr j =>
    exact coord_diff (L j).b _ _ h v

variable [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [Module.Finite F U] [Nontrivial U] [∀ i, Module.Finite F (V i)]

def sections : (scheme S L).family.Sections :=
  (scheme S L).splitSections (includeLine S L) (line_same S L) (line_other S L)

theorem sections_eq (v : FourthPower.Space F U) :
    (base S).fourth.e ((sections S L).block a v) =
      PiTensorProduct.map (retained S L a) ((base S).fourth.e v) :=
  (scheme S L).insert_eq (includeLine S L) a v

end GI.Vector.Coordinates.Join.Quartic
