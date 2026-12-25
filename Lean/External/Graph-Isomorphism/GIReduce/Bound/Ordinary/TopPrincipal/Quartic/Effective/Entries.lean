module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Program
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Units

@[expose] public section

/-!
# Correctness of the successive matrix products

The scalar program reads individual matrix entries in the ambient
basis. Neither a tensor isomorphism nor its matrix is an input.
-/

namespace GI.Vector.Coordinates.Decompose.Effective

open Module GI.FiniteAlgebra
open scoped TensorProduct

variable {F X R U : Type} [Field F] [AddCommGroup U] [Module F U]

structure Listing (l : List R) : Prop where
  nodup : l.Nodup
  full : ∀ i, i ∈ l

theorem Listing.univ [Fintype R] [DecidableEq R] {l : List R} (h : Listing l) :
    l.toFinset = Finset.univ :=
  Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (h.full i)

theorem Listing.length [Fintype R] {l : List R} (h : Listing l) :
    l.length = Fintype.card R := by
  classical
  rw [← List.toFinset_card_of_nodup h.nodup,h.univ,Finset.card_univ]

variable [DecidableEq F]

theorem dot_run (f : R → F) (l : Entries R F) :
    (dot f l).run arithmetic = (l.map fun p => f p.1 * p.2).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨i,x⟩
    simp only [dot,Query.run,Query.run_bind,arithmetic,ih,List.map_cons,List.sum_cons]

theorem dot_load [Fintype R] {l : List R} (h : Listing l) (f v : R → F) :
    (dot f (load l v)).run arithmetic = ∑ i, f i * v i := by
  classical
  rw [dot_run,load,List.map_map,← List.sum_toFinset _ h.nodup,h.univ]
  rfl

omit [DecidableEq F] in
theorem lookup_load [DecidableEq R] (l : List R) (v : R → F) (i : R) (h : i ∈ l) :
    lookup i (load l v) = v i := by
  induction l with
  | nil => contradiction
  | cons r l ih =>
    rw [load,List.map_cons,lookup]
    split
    · rename_i he
      rw [he]
    · rename_i he
      exact ih ((List.mem_cons.mp h).resolve_left he)

theorem step_run [Fintype R] {l : List R} (h : Listing l)
    (a : Basis R F U) (A : End F U) (x : U) :
    (step l (fun r c => a.repr (A (a c)) r) (load l (a.repr x))).run arithmetic =
      load l (a.repr (A x)) := by
  rw [step,Query.visit_run]
  apply List.map_congr_left
  intro r _
  rw [Query.run_bind,Query.run,dot_load h]
  have he : A x = ∑ c, a.repr x c • A (a c) := by
    simpa only [map_sum,map_smul] using congrArg A (a.sum_repr x).symm
  congr 1
  change _ = a.coord r (A x)
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_smul,smul_eq_mul,Basis.coord_apply,mul_comm]

namespace Input

variable {G : Type} [Group G] {V : X → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {I : X → Type} {ρ : LinearRight F G U} {π : G →* Equiv.Perm X}
    (D : Input F X R I) (S : System ρ π V) (a : Basis R F U) (b : ∀ i, Basis (I i) F (V i))

structure Valid : Prop where
  rows : Listing D.rows
  slots : Listing D.slots
  columns : Listing D.columns
  unit : ∀ i j k r c, D.unit i j k r c =
    a.repr (S.f i (Units.matrix (b i) j k) (a c)) r

variable [Fintype R] (h : D.Valid S a b)

include h in
theorem apply_run (j k : ∀ i, I i) (x : U) (xs : List X) :
    (D.applySlots j k (a.repr x) xs).run arithmetic =
      load D.rows (a.repr (Units.product b S xs j k x)) := by
  induction xs with
  | nil => simp only [applySlots,Query.run,Units.product,List.map_nil,List.prod_nil,one_apply_eq_self]
  | cons i xs ih =>
    have he : D.unit i (j i) (k i) = fun r c =>
        a.repr (S.f i (Units.matrix (b i) (j i) (k i)) (a c)) r :=
      funext fun r => funext fun c => h.unit _ _ _ r c
    rw [applySlots,Query.run_bind,ih,he,step_run h.rows]
    simp only [Units.product,List.map_cons,List.prod_cons,mul_apply_eq_comp]

variable [DecidableEq R] [Fintype X] [DecidableEq X] [∀ i, DecidableEq (I i)]
    [Module.Finite F U] [Nontrivial U] [∀ i, Module.Finite F (V i)]

include h in
theorem evaluate (j k : ∀ i, I i) (x : U) (r : R) :
    lookup r ((D.applySlots j k (a.repr x) D.slots).run arithmetic) =
      (Basis.piTensorProduct b).repr (Units.tensorIso S x) k *
        a.repr ((Units.tensorIso S).symm (Basis.piTensorProduct b j)) r := by
  rw [D.apply_run S a b h,lookup_load _ _ _ (h.rows.full r),
    Units.evaluate b S _ h.slots.nodup h.slots.full,map_smul,Finsupp.smul_apply,smul_eq_mul]

end Input
end GI.Vector.Coordinates.Decompose.Effective
