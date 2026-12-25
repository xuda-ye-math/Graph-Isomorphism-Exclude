module

public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Primitive central idempotents as labels

In a finite ring every central idempotent is a sum of nonzero primitive
central idempotents. Transporting just these labels therefore detects the
pointwise stabilizer of all central idempotents. No semisimplicity is
required for this part of the argument.
-/

namespace GI.FiniteAlgebra

variable {B C : Type*} [Ring B] [Ring C]

def FixesLabels (e : B ≃+* B) : Prop :=
  ∀ b, IsIdempotentElem b → (∀ x, b*x = x*b) → e b = b

def IsLabel (b : B) : Prop :=
  IsIdempotentElem b ∧ (∀ x, b*x = x*b) ∧ b ≠ 0 ∧
    ∀ a, IsIdempotentElem a → (∀ x, a*x = x*a) → a*b = a → a = 0 ∨ a = b

abbrev Label (B : Type*) [Ring B] := {b : B // IsLabel b}

theorem label_mul_eq_zero {b c : Label B} (h : b ≠ c) : b.val * c.val = 0 := by
  have hb := b.property
  have hc := c.property
  have hi := IsIdempotentElem.mul_of_commute (show Commute b.val c.val from hb.2.1 _)
    hb.1 hc.1
  have hz (x : B) : b.val * c.val * x = x * (b.val * c.val) := by
    rw [mul_assoc, hc.2.1, ← mul_assoc, hb.2.1 x, mul_assoc]
  have he : b.val * c.val * b.val = b.val * c.val := by
    rw [mul_assoc, hc.2.1, ← mul_assoc, hb.1.eq]
  have hf : b.val * c.val * c.val = b.val * c.val := by rw [mul_assoc, hc.1.eq]
  by_contra hn
  exact h (Subtype.ext (((hb.2.2.2 _ hi hz he).resolve_left hn).symm.trans
    ((hc.2.2.2 _ hi hz hf).resolve_left hn)))

theorem map_central (e : B ≃+* C) {b : B} (h : ∀ x, b*x = x*b) :
    ∀ y, e b * y = y * e b := by
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← map_mul, ← map_mul, h]

theorem IsLabel.map {b : B} (hb : IsLabel b) (e : B ≃+* C) : IsLabel (e b) := by
  refine ⟨hb.1.map e, map_central e hb.2.1,
    fun h => hb.2.2.1 (e.map_eq_zero_iff.mp h), ?_⟩
  intro a ha hc he
  have h : e.symm a * b = e.symm a := by
    apply e.injective
    rw [map_mul, e.apply_symm_apply, he]
  rcases hb.2.2.2 _ (ha.map e.symm) (map_central e.symm hc) h with hz | hz
  · exact Or.inl (e.symm.map_eq_zero_iff.mp hz)
  · exact Or.inr ((e.apply_symm_apply a).symm.trans (congrArg e hz))

def labelPerm (e : B ≃+* B) : Equiv.Perm (Label B) where
  toFun b := ⟨e b.val,b.property.map e⟩
  invFun b := ⟨e.symm b.val,b.property.map e.symm⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

theorem labelPerm_trans (e f : B ≃+* B) :
    labelPerm (e.trans f) = labelPerm f * labelPerm e := rfl

private theorem size_lt [Finite B] {a b : B} (hb : IsIdempotentElem b)
    (hc : ∀ x, b*x = x*b) (he : a*b = a) (hne : a ≠ b) :
    {x : B | x*a = x}.ncard < {x : B | x*b = x}.ncard := by
  have hs : {x : B | x*a = x} ⊆ {x : B | x*b = x} := by
    intro x hx
    change x*a = x at hx
    change x*b = x
    exact (congrArg (· * b) hx).symm.trans (by rw [mul_assoc, he, hx])
  refine Set.ncard_lt_ncard ?_
  apply (Set.ssubset_iff_of_subset hs).mpr
  exact ⟨b,hb.eq,fun h => hne (he.symm.trans ((hc a).symm.trans h))⟩

theorem label_sum [Finite B] (b : B) (hb : IsIdempotentElem b) (hc : ∀ x, b*x = x*b) :
    ∃ xs : List (Label B), (xs.map Subtype.val).sum = b := by
  by_cases hz : b = 0
  · exact ⟨[], hz.symm⟩
  by_cases hp : IsLabel b
  · exact ⟨[⟨b,hp⟩],by simp⟩
  have hn : ¬ ∀ a, IsIdempotentElem a → (∀ x, a*x = x*a) → a*b = a → a = 0 ∨ a = b :=
    fun h => hp ⟨hb,hc,hz,h⟩
  push Not at hn
  obtain ⟨a,ha,hca,he,hne,hnb⟩ := hn
  have ht : IsIdempotentElem (b-a) := ha.sub hb he ((hc a).trans he)
  have htc (x : B) : (b-a)*x = x*(b-a) := by rw [sub_mul, mul_sub, hc, hca]
  obtain ⟨xs,hx⟩ := label_sum a ha hca
  obtain ⟨ys,hy⟩ := label_sum (b-a) ht htc
  exact ⟨xs ++ ys,by rw [List.map_append, List.sum_append, hx, hy, add_sub_cancel]⟩
termination_by {x : B | x*b = x}.ncard
decreasing_by
  · exact size_lt hb hc he hnb
  · exact size_lt hb hc (by rw [sub_mul, hb.eq, he]) (by simpa using hne)

theorem fixesLabels_iff (e : B ≃+* B) [Finite B] :
    FixesLabels e ↔ ∀ l : Label B, e l.val = l.val := by
  refine ⟨fun h l => h _ l.property.1 l.property.2.1, ?_⟩
  intro h b hb hc
  obtain ⟨xs,rfl⟩ := label_sum b hb hc
  rw [map_list_sum, List.map_map, show e ∘ Subtype.val = (Subtype.val : Label B → B) from funext h]

theorem fixesLabels_iff_perm (e : B ≃+* B) [Finite B] :
    FixesLabels e ↔ labelPerm e = 1 := by
  rw [fixesLabels_iff]
  exact ⟨fun h => Equiv.ext fun l => Subtype.ext (h l),
    fun h l => congrArg Subtype.val (Equiv.Perm.congr_fun h l)⟩

end GI.FiniteAlgebra
