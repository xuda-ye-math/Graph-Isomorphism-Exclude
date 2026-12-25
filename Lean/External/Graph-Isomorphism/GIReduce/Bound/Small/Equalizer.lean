module

public import GIReduce.Position.Equalizer.Intersect
public import GITheory.Bound.Small.Both

@[expose] public section

/-!
# Equality on quotient positions

The faithful action of the permutation cover supports membership
and compression. A second action supplies the anchors of a wreath
quotient. The kernel can be nontrivial. If the second input subgroup
contains that kernel then the first projection of the agreeing pairs
is already the full lifted intersection.
-/

namespace GI.Faithful.Positions

open GI.Position GI.Position.Batches GI.Position.Equalizer GI.FiniteAlgebra.Transport

variable {S T X P : Type} [Group S] [Group T] (w : S →* Wreath T X)

def combined (ρ : RightAction S P) (hi : Function.Injective ρ.toPerm)
    (ps : List P) (hp : ∀ x, x ∈ ps) (xs : List X) (hx : ∀ x, x ∈ xs)
    (ts : List T) (ht : ∀ t, t ∈ ts) : Domain w (P ⊕ (X × T)) where
  action := ρ.sum (domains w)
  injective := by
    intro g h he
    apply ρ.eq_of_act_eq hi
    intro x
    apply Sum.inl.inj (β := X × T)
    change (ρ.sum (domains w)).act (.inl x) g = (ρ.sum (domains w)).act (.inl x) h
    rw [← RightAction.inv_toPerm_apply,← RightAction.inv_toPerm_apply,he]
  anchor x := .inr (anchor T x)
  exact x := by
    rw [show (WreathAction.slots w).idle x = (domains w).stabilizer (anchor T x) from
      regular_idle w x]
    ext g
    rw [RightAction.mem_stabilizer,RightAction.mem_stabilizer,RightAction.sum_inr,
      Sum.inr.injEq]
  points := ps.map Sum.inl ++ (xs ×ˢ ts).map Sum.inr
  complete := by
    rintro (p|⟨x,t⟩)
    · exact List.mem_append_left _ (List.mem_map_of_mem (hp p))
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_product.mpr ⟨hx x,ht t⟩))

variable [Fintype X]

theorem agreement (z : S × S) : agrees w Finset.univ z ↔ w z.1 = w z.2 := by
  rw [agrees,WreathAction.lock_iff,map_mul,map_inv]
  constructor
  · intro h
    apply mul_inv_eq_one.mp
    exact Wreath.ext (funext fun i => (h i (Finset.mem_univ i)).2)
      (Equiv.Perm.ext fun i => (h i (Finset.mem_univ i)).1)
  intro h
  rw [h,mul_inv_cancel]
  exact fun _ _ => ⟨rfl,rfl⟩

variable [DecidableEq X] [Fintype P] [DecidableEq P] [DecidableEq S]
    {w} (R : Domain w P) (D : Tables.Subset.Domain X) (q : Coupling.Pair S)

theorem paired :
    answers (run R D q).answer =
      {z | z.1 ∈ q.left.solutions ∧ z.2 ∈ q.right.solutions ∧ w z.1 = w z.2} := by
  have h := (compute_spec R D (member R) (member_spec R) (Fintype.card X)
    Finset.univ Finset.card_univ.le).1 (input q) (root_ready w _)
  refine h.trans ?_
  ext x
  simp only [constrained,Set.mem_ofPred_eq,input_iff,agreement,and_assoc]

theorem exact (h : w.ker ≤ listGroup q.right.generators) :
    answers (intersect R D q) = q.solutions := by
  rw [intersect,BudgetTest.shorten_exact _ (Sift.fastMember_correct _ R.injective _ R.complete)]
  have image (r : Option (GeneratorCoset (S × S))) :
      answers (r.map (GeneratorCoset.project (MonoidHom.fst S S))) = Prod.fst '' answers r := by
    cases r with
    | none => exact (Set.image_empty _).symm
    | some c => exact GeneratorCoset.project_correct _ _
  rw [image,paired]
  ext x
  constructor
  · rintro ⟨z,⟨hl,hr,he⟩,rfl⟩
    have ht : z.1 * z.2⁻¹ ∈ w.ker :=
      MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,he,mul_inv_cancel])
    refine ⟨hl,?_⟩
    change z.1 ∈ RightSet _ _
    rw [rightSet_eq_of_mem (show z.2 ∈ RightSet _ _ from hr)]
    exact h ht
  intro hx
  exact ⟨(x,x),⟨hx.1,hx.2,rfl⟩,rfl⟩

theorem short {Y : Type} [Finite Y] (φ : S →* Equiv.Perm Y) (hi : Function.Injective φ)
    {z : GeneratorCoset S} (h : intersect R D q = some z) :
    z.generators.length ≤ Nat.card Y ^ 2 := by
  have : Finite S := Finite.of_injective _ hi
  obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [sq]
  exact compressWith_length φ hi (Sift.fastMember_correct _ R.injective _ R.complete) u.generators

end GI.Faithful.Positions
