module

public import GIReduce.Algebra.Finite.Selection.Frobenius
public import GIReduce.Algebra.Finite.Split

@[expose] public section

/-!
# A list of all primitive labels from coordinates

The list implementation refines the proved finite-set split. It tries
the p scalar values for each surviving piece, removes zero and eliminates
duplicates after every pass. Product coordinates and basis reconstruction
are needed only for the correctness and length proofs.
-/

namespace GI.FiniteAlgebra.Solvable

open Module

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    [DecidableEq A] {J : Type*}

def cuts (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) A] (x y : A) : List A :=
  (List.range p).map fun (k : ℕ) => cut p x k * y

omit [DecidableEq A] in
theorem mem_cuts (x y z : A) : z ∈ cuts p x y ↔ ∃ c : ZMod p, cut p x c * y = z := by
  rw [cuts,List.mem_map]
  constructor
  · rintro ⟨k,_,rfl⟩
    exact ⟨k,rfl⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c.val,List.mem_range.mpr c.val_lt,by rw [ZMod.natCast_zmod_val]⟩

def splitList (v : J → A) : List J → List A
  | [] => if 1 = (0 : A) then [] else [1]
  | t :: ts =>
    (((splitList v ts).flatMap (cuts p (v t))).filter fun z => decide (z ≠ 0)).dedup

theorem splitList_nodup (v : J → A) (xs : List J) : (splitList (p := p) v xs).Nodup := by
  cases xs with
  | nil => simp [splitList]; split <;> simp
  | cons t ts => exact List.nodup_dedup _

theorem splitList_exact (v : J → A) (xs : List J) :
    (splitList (p := p) v xs).toFinset = separate (p := p) v xs := by
  induction xs with
  | nil =>
    ext z
    simp only [splitList,separate,Finset.mem_erase,Finset.mem_singleton,List.mem_toFinset]
    split <;> simp_all
  | cons t ts ih =>
    ext z
    simp only [splitList,separate,List.mem_toFinset,List.mem_dedup,List.mem_filter,
      List.mem_flatMap,mem_cuts,decide_eq_true_eq,Finset.mem_erase,Finset.mem_biUnion,← ih,
      Finset.mem_image,Finset.mem_univ,true_and]
    exact and_comm

variable (a : Coordinates (ZMod p) A)

def projections : List A := splitList (p := p) (fixedRows a).get (List.finRange _)

theorem projections_nodup : (projections a).Nodup := splitList_nodup _ _

variable [Finite A] [IsReduced A]

theorem projections_exact (z : A) : z ∈ projections a ↔ IsLabel z := by
  classical
  let _ (I : MaximalSpectrum A) := Ideal.Quotient.field I.asIdeal
  let e := (IsArtinianRing.equivPi A).restrictScalars (ZMod p)
  obtain ⟨b,hb⟩ := fixedRows_basis a
  rw [projections,← List.mem_toFinset,splitList_exact,
    show (fixedRows a).get = fun i => (b i).val from (funext hb).symm,
    separate_complete e b _ (List.nodup_finRange _) List.mem_finRange,
    label_iff_single e.toRingEquiv]
  rfl

theorem splitList_bound (xs : List (Fin (fixedRows a).length)) (hx : xs.Nodup) :
    (splitList (p := p) (fixedRows a).get xs).length ≤ a.tests.length := by
  classical
  let _ (I : MaximalSpectrum A) := Ideal.Quotient.field I.asIdeal
  let _ := Fintype.ofFinite (MaximalSpectrum A)
  let e := (IsArtinianRing.equivPi A).restrictScalars (ZMod p)
  obtain ⟨b,hb⟩ := fixedRows_basis a
  rw [← List.toFinset_card_of_nodup (splitList_nodup _ _),splitList_exact,
    show (fixedRows a).get = fun i => (b i).val from (funext hb).symm]
  refine (separate_count e b _ hx).trans ?_
  rw [← fixedSpace_finrank e]
  exact (Submodule.finrank_le _).trans (rank_le_tests a.tests a.separates)

def labels : List (Label A) :=
  (projections a).attach.map fun x => ⟨x.val,(projections_exact a _).mp x.property⟩

theorem labels_full (b : Label A) : b ∈ labels a := by
  have h := (projections_exact a _).mpr b.property
  exact List.mem_map.mpr ⟨⟨_,h⟩,List.mem_attach _ _,rfl⟩

theorem labels_length : (labels a).length ≤ a.tests.length := by
  rw [labels,List.length_map,List.length_attach]
  exact splitList_bound a _ (List.nodup_finRange _)

@[instance_reducible] def labelType : Fintype (Label A) := Fintype.ofList (labels a) (labels_full a)

end GI.FiniteAlgebra.Solvable
