module

public import GIReduce.Bound.Inflation.Direct
public import GIReduce.Bound.Intersection.Diagonal

@[expose] public section

/-!
# A single diagonal comparison on a correlated coset

A homomorphism to a small permutation image may have an arbitrary
kernel. Restrict it to the supplied pair subgroup for both sifting
and lifting. This retains all correlations between the two sides.
-/

namespace GI.Faithful.Inflated

open GI.Position GI.FiniteAlgebra.Transport

variable {H S : Type} [Group H] [Group S] {d n m : ℕ}
    (R : Numbered d n H) (f : S →* H) (a : GeneratorCoset (S × S))

def square : Numbered d (n+n) (H × H) where
  action := Wreath.square R.action
  injective := Wreath.square_injective _ R.injective
  gens := productGenerators R.gens R.gens
  generated := by
    rw [listGroup_product,R.generated]
    exact top_unique fun _ _ => ⟨Subgroup.mem_top _,Subgroup.mem_top _⟩
  classBound := Wreath.product_class R.classBound R.classBound

def test : Input d :=
  (square R).request (a.project (f.prodMap f)) (Paired.diagonalCoset R.gens)

theorem test_degree : (test R f a).degree = n+n := rfl

theorem test_size : (test R f a).measure ≤ (n+n+2)^5 :=
  (square R).request_length _ _

variable (u : S →* Equiv.Perm (Fin m)) (hu : Function.Injective u)

def restricted : Lifts (f.prodMap f) (listGroup a.generators) :=
  Lifts.compute (Wreath.square u) (square R).action (Wreath.square_injective _ hu)
    (square R).injective (f.prodMap f) a.generators

theorem kernel_length :
    (restricted R f a u hu).kernel.length ≤ a.generators.length + (n+n+(m+m)) * (m+m+(n+n)) :=
  Lifts.kernelList_length _ _ (Wreath.square_injective _ hu) _ _

def lift (r : (test R f a).Reply) : Option (GeneratorCoset (S × S)) :=
  (restricted R f a u hu).pullAnswer a.rep ((square R).recover r)

theorem lift_exact (r : (test R f a).Reply) (hr : (test R f a).Good r) (x : S × S) :
    x ∈ answers (lift R f a u hu r) ↔ x ∈ a.solutions ∧ f x.1 = f x.2 := by
  have he := (square R).recover_exact (a.project (f.prodMap f)) (Paired.diagonalCoset R.gens) r hr
  rw [GeneratorCoset.project_correct, Paired.diagonalCoset_exact R.generated] at he
  have hs : (GeneratorCoset.interpret ((square R).recover r)).solutions ⊆
      (f.prodMap f) '' a.solutions := by rw [he]; exact Set.inter_subset_left
  unfold answers lift
  rw [Lifts.pullAnswer_exact _ _ _ hs, he]
  change x ∈ a.solutions ∧ (f.prodMap f) x ∈ (f.prodMap f) '' a.solutions ∧ f x.1 = f x.2 ↔ _
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,Set.mem_image_of_mem _ h.1,h.2⟩⟩

variable [DecidableEq S]

def member : List (S × S) → S × S → Bool :=
  Sift.fastMember (RightAction.ofPerm (Wreath.square u)) (List.finRange (m+m))

include hu in
theorem member_spec : MembershipSpec (member u) := by
  apply Sift.fastMember_correct _ _ _ List.mem_finRange
  rw [RightAction.toPerm_ofPerm]
  exact Wreath.square_injective _ hu

def restore (r : (test R f a).Reply) : Option (GeneratorCoset (S × S)) :=
  BudgetTest.shorten (member u) (lift R f a u hu r)

theorem restore_exact (r : (test R f a).Reply) (hr : (test R f a).Good r) (x : S × S) :
    x ∈ answers (restore R f a u hu r) ↔ x ∈ a.solutions ∧ f x.1 = f x.2 := by
  rw [restore, BudgetTest.shorten_exact _ (member_spec u hu)]
  exact lift_exact R f a u hu r hr x

theorem restore_length (r : (test R f a).Reply) {b : GeneratorCoset (S × S)}
    (hb : restore R f a u hu r = some b) :
    b.generators.length ≤ (m+m)^2 := by
  have : Finite S := Finite.of_injective u hu
  obtain ⟨c,_,rfl⟩ := Option.map_eq_some_iff.mp hb
  have h := compressWith_length (Wreath.square u) (Wreath.square_injective _ hu)
    (member_spec u hu) c.generators
  rwa [Nat.card_fin,← sq] at h

end GI.Faithful.Inflated
