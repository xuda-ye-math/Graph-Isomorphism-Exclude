module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Compare
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Scheme

@[expose] public section

/-!
# Equality via local line projectors

Retain a whole ambient vector at a fixed position, supported on its
selected line. The inclusion of that line is injective. Consequently
the test only needs the local projectors, with no normalization of the
line vectors. Moving positions use identity matrices.
-/

namespace GI.Vector.Coordinates.Decompose.Effective

variable {F X R : Type} {I : X → Type}

def bySlot : Four (∀ i, I i) ≃ (∀ i, Four (I i)) where
  toFun j i := ((j.1.1 i,j.1.2 i),(j.2.1 i,j.2.2 i))
  invFun r := ((fun i => (r i).1.1,fun i => (r i).1.2),
    (fun i => (r i).2.1,fun i => (r i).2.2))
  left_inv _ := rfl
  right_inv _ := rfl

namespace Input

variable (D : Input F X R I)

def output := ((D.columns ×ˢ D.columns) ×ˢ (D.columns ×ˢ D.columns)).map bySlot

theorem output_length : D.output.length = D.columns.length ^ 4 := by
  simp only [output,List.length_map,List.length_product,show 4 = 2 + 2 from rfl,pow_add,sq]

theorem output_listing [Fintype (∀ i, I i)] (h : Listing D.columns) :
    Listing D.output := by
  refine ⟨h.prod.prod.nodup.map bySlot.injective,fun r =>
    List.mem_map.mpr ⟨bySlot.symm r,h.prod.prod.full _,bySlot.apply_symm_apply _⟩⟩

end Input

end GI.Vector.Coordinates.Decompose.Effective

namespace GI.Vector.Coordinates.Join.Quartic

open GI.FiniteAlgebra Module GI.Vector.Affine.Frame Decompose.Effective
open scoped TensorProduct

variable {F G U X J : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {ρ : LinearRight F G U} {π : G →* Equiv.Perm X}
    (S : Decompose.System ρ (extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))
    (t : Label S L)

noncomputable def includeLine :
    ∀ i, (parts S L i).W (t i) →ₗ[F] FourthPower.Space F (V i)
  | .inl _ => LinearMap.id
  | .inr j => (LinearMap.id : F →ₗ[F] F).smulRight ((L j).b (t (.inr j)))

theorem includeLine_injective (i : X ⊕ J) : Function.Injective (includeLine S L t i) := by
  cases i with
  | inl _ => exact Function.injective_id
  | inr j => exact smul_left_injective F ((L j).b.ne_zero (t (.inr j)))

noncomputable def retained (i : X ⊕ J) : End F (FourthPower.Space F (V i)) :=
  (includeLine S L t i).comp ((parts S L i).q (t i))

theorem retained_moving (i : X) : retained S L t (.inl i) = LinearMap.id := rfl

theorem retained_fixed (j : J) : retained S L t (.inr j) =
    Decompose.Units.matrix (L j).b (t (.inr j)) (t (.inr j)) := rfl

variable [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [Module.Finite F U] [Nontrivial U] [∀ i, Module.Finite F (V i)]

theorem retained_apply (x : U) :
    quotientMap (retained S L t) (fourth F (Decompose.Units.tensorIso S) (FourthPower.tensor F x)) =
      PiTensorProduct.map (includeLine S L t)
        ((scheme S L).projection t (FourthPower.tensor F x)) := by
  unfold quotientMap retained
  rw [LinearMap.comp_apply,PiTensorProduct.map_comp]
  rfl

variable {R : Type} [Fintype R] [DecidableEq R] [DecidableEq F] {I : X ⊕ J → Type}
    [∀ i, DecidableEq (I i)] [Fintype (∀ i, I i)]
    (D : Input F (X ⊕ J) R I) (a : Basis R F U) (b : ∀ i, Basis (I i) F (V i))
    (h : D.Valid S a b) (p : ∀ i, Four (I i) → Four (I i) → F)
    (hp : MatrixRows b (fun i => fourBasis (b i)) (retained S L t) p)

include h hp in
theorem retained_compare (x y : U) :
    let ans := (D.compare D.output (assemble p) (a.repr x) (a.repr y)).run arithmetic
    ans ≠ none ∧ (ans = some true ↔
      (scheme S L).projection t (FourthPower.tensor F x) =
      (scheme S L).projection t (FourthPower.tensor F y)) := by
  have he := D.compare_run S a b h _ _ p hp _ (D.output_listing h.columns) x y
  rw [retained_apply,retained_apply] at he
  exact ⟨he.1,he.2.trans
    (map_injective (includeLine S L t) (includeLine_injective S L t)).eq_iff⟩

end GI.Vector.Coordinates.Join.Quartic
