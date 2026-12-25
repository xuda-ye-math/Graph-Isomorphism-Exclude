module

public import GIReduce.Auxiliary.Normalization.Combine
public import GIReduce.Algebra.Finite.Transport.Result
public import GITheory.Auxiliary.SingleExponential.Operators.Table

@[expose] public section

/-!
# Restoring an ordered local table

One smaller reply is extended by the omitted subgroup and the tail
for its own fiber. Merge the fibers and compress the result before
transporting it to the original domain at the indicated endpoint.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Centers

open GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch GI.Position.BudgetTest
open GI.Auxiliary.Normalization GI.Position.Batches

variable {G H : Type} [Group G] [Group H]

section Branch

variable {L J : Subgroup H} (l : List H) (hl : listGroup l = L)

def branch (r : H) (a : Option (GeneratorCoset J)) : Option (GeneratorCoset H) :=
  a.map fun z => ⟨l ++ z.generators.map J.subtype,z.rep.val * r⟩

include hl in
theorem member [L.Normal] (r : H) (a : Option (GeneratorCoset J)) (g : H) :
    g ∈ answers (branch l r a) ↔
      ∃ b : L, ∃ t ∈ answers a, b.val*t.val*r = g := by
  cases a with
  | none =>
    change False ↔ ∃ b : L, ∃ t ∈ (∅ : Set J), _
    simp
  | some z =>
    change g ∈ RightSet (listGroup (l ++ z.generators.map J.subtype)) (z.rep.val * r) ↔
      ∃ b : L, ∃ t ∈ RightSet (listGroup z.generators) z.rep, _
    rw [mem_rightSet,listGroup_append,hl,listGroup_map,Subgroup.mem_sup_of_normal_left]
    constructor
    · rintro ⟨b,hb,_,⟨u,hu,rfl⟩,e⟩
      refine ⟨⟨b,hb⟩,u*z.rep,(mul_mem_rightSet _ _ _).mpr hu,?_⟩
      exact (show b*(u.val*z.rep.val)*r = b*u.val*(z.rep.val*r) by simp only [mul_assoc]).trans
        (eq_mul_inv_iff_mul_eq.mp e)
    rintro ⟨b,t,ht,rfl⟩
    refine ⟨b.val,b.property,_,⟨t*z.rep⁻¹,ht,rfl⟩,?_⟩
    simp [mul_assoc]

include hl in
theorem branch_exact [L.Normal] (r : H) (a : Option (GeneratorCoset J)) {S : Set H}
    (test : ∀ b : L, ∀ t : J, b.val*t.val*r ∈ S ↔ t ∈ answers a) :
    answers (branch l r a) = S ∩ RightSet (L ⊔ J) r := by
  ext g
  rw [member l hl,Set.mem_inter_iff,mem_rightSet]
  constructor
  · rintro ⟨b,t,ht,rfl⟩
    rw [mul_inv_cancel_right]
    exact ⟨(test b t).mpr ht,Subgroup.mul_mem_sup b.property t.property⟩
  rintro ⟨hg,h⟩
  obtain ⟨b,hb,u,hu,e⟩ := Subgroup.mem_sup_of_normal_left.mp h
  have eq := eq_mul_inv_iff_mul_eq.mp e
  refine ⟨⟨b,hb⟩,⟨u,hu⟩,(test ⟨b,hb⟩ ⟨u,hu⟩).mp ?_,eq⟩
  exact eq.symm ▸ hg

open Classical in
def constant (S : Set H) (r : H) : Option (GeneratorCoset H) :=
  if r ∈ S then some ⟨l,r⟩ else none

include hl in
theorem constant_exact (S : Set H) (r : H) (test : ∀ b ∈ L, b*r ∈ S ↔ r ∈ S) :
    answers (constant l S r) = S ∩ RightSet L r := by
  ext g
  rw [constant,Set.mem_inter_iff,mem_rightSet]
  have e (h : g*r⁻¹ ∈ L) : g ∈ S ↔ r ∈ S := by simpa using test _ h
  split
  · change g*r⁻¹ ∈ listGroup l ↔ _
    rw [hl]
    exact ⟨fun h => ⟨(e h).mpr ‹_›,h⟩,And.right⟩
  exact iff_of_false id fun h => ‹r ∉ S› ((e h.2).mp h.1)

end Branch

section Merge

variable {L : Subgroup H} {S : Set H} (l : List H) (hl : Covers L l)
    (a : Fin l.length → Option (GeneratorCoset H))
    (e : ∀ i, answers (a i) = S ∩ RightSet L (l.get i))

include hl e in
theorem united : (⋃ z ∈ List.ofFn a, (GeneratorCoset.interpret z).solutions) = S := by
  ext g
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨z,hz,hg⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact (e i ▸ (show g ∈ answers (a i) from hg) : g ∈ S ∩ RightSet L (l.get i)).1
  intro hg
  obtain ⟨r,hr,ht⟩ := hl g
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
  exact ⟨a i,List.mem_ofFn.mpr ⟨i,rfl⟩,show g ∈ answers (a i) by rw [e]; exact ⟨hg,ht⟩⟩

def merge [Finite H] (test : List H → H → Bool) (ok : MembershipSpec test)
    (ht : TernaryClosed S) : Output S where
  answer := shorten test (GeneratorCoset.merge (List.ofFn a))
  exact := by
    rw [shorten_exact _ ok]
    have he := united l hl a e
    exact (GeneratorCoset.merge_correct _ (he.symm ▸ ht)).trans he
  short := shorten_limit _ ok _

end Merge

end GI.Auxiliary.SingleExponential.Operators.Centers
