module

public import GIReduce.Algebra.Finite.Additive
public import GITheory.Group.Sift.Rebuild

@[expose] public section

/-!
# Complete cosets with a count of terminal calls

The count charges one for a scalar or trivial leaf. A split may make
an auxiliary call of cost at most `extra`. Keeping one unit of this
allowance unused per nonempty recursion tree pays for the join when
two trees are combined. Coset branches simply add their counts.
-/

namespace GI.FiniteAlgebra.Dispatch

open Transport

variable {G H P : Type*} [Group G] [Group H] {S T : Set G} {extra a b : ℕ}

structure Result (S : Set G) (extra budget : ℕ) where
  answer : Option (GeneratorCoset G)
  correct : answers answer = S
  work : ℕ
  bound : work + extra ≤ budget * (extra+1)

namespace Result

def leaf (out : Option (GeneratorCoset G)) (ok : answers out = S) : Result S extra 1 :=
  ⟨out,ok,1,by omega⟩

def relax (r : Result S extra a) (h : a ≤ b) : Result S extra b :=
  ⟨r.answer,r.correct,r.work,r.bound.trans (Nat.mul_le_mul_right _ h)⟩

def replace (r : Result S extra a) (he : S = T) : Result T extra a :=
  ⟨r.answer,r.correct.trans he,r.work,r.bound⟩

def shorten [Fintype P] [DecidableEq P] [DecidableEq G] (r : Result S extra a)
    (π : RightAction G P) (xs : List P) (hπ : Function.Injective π.toPerm) (hx : ∀ x, x ∈ xs) :
    Result S extra a where
  answer := r.answer.map fun z => ⟨compressWith (Sift.fastMember π xs) z.generators,z.rep⟩
  correct := by
    refine Eq.trans ?_ r.correct
    cases r.answer with
    | none => rfl
    | some z =>
      change RightSet (listGroup (compressWith _ z.generators)) z.rep =
        RightSet (listGroup z.generators) z.rep
      rw [(Sift.fastCompress_correct π hπ xs hx z.generators).1]
  work := r.work
  bound := r.bound

theorem short [Fintype P] [DecidableEq P] [DecidableEq G] (r : Result S extra a)
    (π : RightAction G P) (xs : List P) (hπ : Function.Injective π.toPerm) (hx : ∀ x, x ∈ xs)
    {z : GeneratorCoset G} (hz : (r.shorten π xs hπ hx).answer = some z) :
    z.generators.length ≤ Nat.card P * Nat.card P := by
  obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp hz
  exact (Sift.fastCompress_correct π hπ xs hx u.generators).2

def shift (f : H →* G) (u : G) (out : Option (GeneratorCoset H)) :
    Option (GeneratorCoset G) :=
  out.map fun z => ⟨z.generators.map f, f z.rep * u⟩

theorem shift_exact (f : H →* G) (u : G) (out : Option (GeneratorCoset H)) :
    answers (shift f u out) = (fun g => f g * u) '' answers out := by
  cases out with
  | none => exact (Set.image_empty _).symm
  | some z =>
    change RightSet (listGroup (z.generators.map f)) (f z.rep * u) =
      (fun g => f g * u) '' z.solutions
    rw [listGroup_map]
    ext g
    have he : g ∈ RightSet ((listGroup z.generators).map f) (f z.rep * u) ↔
        g * u⁻¹ ∈ RightSet ((listGroup z.generators).map f) (f z.rep) := by
      rw [mem_rightSet,mem_rightSet,mul_inv_rev,mul_assoc]
    rw [he,← project_coset]
    exact exists_congr fun x => and_congr_right' (eq_mul_inv_iff_mul_eq)

theorem shifted_hits (K : Subgroup G) (w : G) (S : Set G) :
    (fun g : K => K.subtype g * w) '' {g | g.val * w ∈ S} = S ∩ RightSet K w := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨hg,(mul_mem_rightSet _ _ _).mpr g.property⟩
  · rintro ⟨hx,h⟩
    exact ⟨⟨x*w⁻¹,h⟩,show x*w⁻¹*w ∈ S from by simpa,inv_mul_cancel_right _ _⟩

def embed {K : Subgroup G} (w : G)
    (r : Result {g : K | g.val * w ∈ S} extra a) :
    Result (S ∩ RightSet K w) extra a :=
  ⟨shift K.subtype w r.answer,by rw [shift_exact,r.correct,shifted_hits],r.work,r.bound⟩

def firstFailure (r : Result S extra a) (h : r.answer = none) (ht : T ⊆ S) (b : ℕ) :
    Result T extra (a+b) := by
  refine ⟨none,?_,r.work,r.bound.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
  have he := r.correct
  rw [h] at he
  exact Set.eq_empty_of_subset_empty (ht.trans he.ge) |>.symm

def combine {U : Set H} (r : Result S extra a) (q : Result U extra b)
    (out : Option (GeneratorCoset G)) (he : answers out = T)
    (cost : ℕ) (hc : cost ≤ extra) : Result T extra (a+b) where
  answer := out
  correct := he
  work := r.work + q.work + cost
  bound := by
    have h := r.bound
    have h' := q.bound
    rw [add_mul]
    omega

end Result
end GI.FiniteAlgebra.Dispatch
