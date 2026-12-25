module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Conversion
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Count

@[expose] public section

/-!
# The explicit fourth power in tensor coordinates

The computation makes the square once and reuses that list to form
the fourth power. Its entries retain their ordered quadruple indices.
-/

namespace GI.Vector.Coordinates.Decompose.Effective

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame
open scoped TensorProduct

variable {F X R : Type} {I : X → Type}

abbrev Four (R : Type) := (R × R) × (R × R)

def square (v : Entries R F) : Plan F (Entries (R × R) F) :=
  Query.visit (fun z : (R × F) × (R × F) =>
    .ask (.mul z.1.2 z.2.2) fun c => .done ((z.1.1,z.2.1),c)) (v ×ˢ v)

variable (f : ∀ q : Op F, Reply q)

theorem square_length (v : Entries R F) :
    ((square v).run f).length = v.length ^ 2 := by
  rw [square,Query.visit_run,List.length_map,List.length_product,sq]

theorem square_count (v : Entries R F) :
    ((square v).requests f).length ≤ v.length ^ 2 := by
  rw [sq,← List.length_product,← Nat.mul_one (v ×ˢ v).length]
  exact Query.visit_count _ _ _ (fun _ _ => Nat.le_refl _)

theorem Listing.prod [Fintype R] {xs : List R} (h : Listing xs) : Listing (xs ×ˢ xs) := by
  classical
  have hf (p : R × R) : p ∈ xs ×ˢ xs := List.mem_product.mpr ⟨h.full _,h.full _⟩
  refine ⟨List.nodup_iff_length_dedup_eq.mpr ?_,hf⟩
  have he : (xs ×ˢ xs).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun p => List.mem_toFinset.mpr (hf p)
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),List.toFinset_dedup,he,Finset.card_univ,
    Fintype.card_prod,List.length_product,h.length]

theorem product_load [Mul F] (xs ys : List R) (v : R → F) :
    ((load xs v) ×ˢ (load ys v)).map (fun z => ((z.1.1,z.2.1),z.1.2 * z.2.2)) =
      load (xs ×ˢ ys) (fun z => v z.1 * v z.2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [load,List.map_cons,List.product_cons,List.map_append,List.map_map] at ih ⊢
    rw [ih]
    rfl

section Correctness

variable [Field F] [DecidableEq F] {U : Type} [AddCommGroup U] [Module F U]

theorem square_run (xs : List R) (a : Basis R F U) (x : U) :
    (square (load xs (a.repr x))).run arithmetic =
      load (xs ×ˢ xs) ((a.tensorProduct a).repr (x ⊗ₜ[F] x)) := by
  rw [square,Query.visit_run]
  simp only [Query.run,arithmetic]
  rw [product_load]
  refine congrArg (load _) (funext ?_)
  rintro ⟨i,j⟩
  rw [Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,mul_comm]

noncomputable abbrev fourBasis (a : Basis R F U) : Basis (Four R) F (FourthPower.Space F U) :=
  (a.tensorProduct a).tensorProduct (a.tensorProduct a)

end Correctness

namespace Input

variable (D : Input F X R I) [DecidableEq R] (z : Pivot R F)

def power [Zero F] (v : R → F) : Plan F (Entries (Four (∀ i, I i)) F) :=
  (D.read z v).bind fun w => (square w).bind square

theorem power_length [Zero F] (v : R → F) :
    ((D.power z v).run f).length = D.columns.length ^ 4 := by
  rw [power,Query.run_bind,Query.run_bind,square_length,square_length,read,Query.visit_run,
    List.length_map,← pow_mul]

theorem power_count [Zero F] (v : R → F) :
    ((D.power z v).requests f).length ≤
      D.columns.length * (D.cost + 1) + (D.columns.length ^ 2 + D.columns.length ^ 4) := by
  rw [power,Query.requests_bind,Query.requests_bind,List.length_append,List.length_append]
  apply Nat.add_le_add (D.read_count f v z)
  apply Nat.add_le_add
  · refine Nat.le_trans (square_count f _) ?_
    rw [read,Query.visit_run,List.length_map]
  · refine Nat.le_trans (square_count f _) ?_
    rw [square_length,read,Query.visit_run,List.length_map,← pow_mul]

variable [Field F] [DecidableEq F] {G U : Type} [Group G] [AddCommGroup U] [Module F U]
    {V : X → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {ρ : LinearRight F G U} {π : G →* Equiv.Perm X}
    (S : System ρ π V) (a : Basis R F U) (b : ∀ i, Basis (I i) F (V i))
    [Fintype R] [Fintype X] [DecidableEq X] [∀ i, DecidableEq (I i)]
    [Module.Finite F U] [Nontrivial U] [∀ i, Module.Finite F (V i)]
    (h : D.Valid S a b)

include h in
theorem power_run (hz : D.Found z) (x : U) :
    (D.power z (a.repr x)).run arithmetic =
      load ((D.columns ×ˢ D.columns) ×ˢ (D.columns ×ˢ D.columns))
        ((fourBasis (Basis.piTensorProduct b)).repr
          (FourthPower.tensor F ((D.factor S a b z)⁻¹ • Units.tensorIso S x))) := by
  rw [power,Query.run_bind,D.read_run S a b h z hz,Query.run_bind,square_run,square_run]
  rfl

end Input
end GI.Vector.Coordinates.Decompose.Effective
