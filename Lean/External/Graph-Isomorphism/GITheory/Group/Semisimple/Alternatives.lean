module

public import GITheory.Group.LinearRoot.Outer

@[expose] public section

/-!
# Two sufficient inputs for the affine dichotomy

The first option is a polynomial outer-order bound in the permutation
degree. The second is a bound on the order and the number of generators
of the simple groups used by the small-group service. Neither option
is required for alternating or projective special linear groups.
-/

namespace GI.Simple

universe u

def ComponentBound (d M c : ℕ) : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    EmbedsSym d T → ∀ b, EmbedsSym b T →
      4 * outerMax T ≤ Nat.card T ^ c ∧
      (4 * outerMax T ≤ b ^ c ∨ Nat.card (MulAut T) ≤ M ^ c)

/-- A sufficient group-only version of the order and generation
requirements of the small-group service. The size cap is M^k. -/
def SmallPresentations (d M k r : ℕ) : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    EmbedsSym d T → ¬ NaturalAlternating T → ¬ ProjectiveLinear.{u,0} T →
      Nat.card T ≤ M ^ k ∧ ∃ s : List T, listGroup s = ⊤ ∧ s.length ≤ r

variable {T : Type*} [Group T] [Finite T] {d M k r c : ℕ}

theorem aut_generators (s : List T) (hs : listGroup s = ⊤) (hl : s.length ≤ r) :
    Nat.card (MulAut T) ≤ Nat.card T ^ r := by
  let f (e : MulAut T) (i : Fin s.length) := e (s.get i)
  have hi : Function.Injective f := by
    intro e g he
    have h : Set.EqOn e.toMonoidHom g.toMonoidHom {x | x ∈ s} := by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
      exact congrFun he i
    have hu := MonoidHom.eqOn_closure h
    rw [show Subgroup.closure {x | x ∈ s} = ⊤ from hs] at hu
    exact MulEquiv.ext fun x => hu (Subgroup.mem_top x)
  refine (Nat.card_le_card_of_injective _ hi).trans ?_
  rw [Nat.card_fun,Nat.card_fin]
  exact Nat.pow_le_pow_right Nat.card_pos hl

theorem regular [IsSimpleGroup T] : EmbedsSym (Nat.card T) T :=
  embedsSym_of_index ⊥ bot_ne_top (by rw [Subgroup.index_bot])

theorem OuterDegree.componentBound (h : OuterDegree.{u} c) : ComponentBound.{u} d M c :=
  fun T _ _ _ _ _ b hb => ⟨h T _ regular,Or.inl (h T b hb)⟩

theorem ComponentBound.of_aut (hc : 26 ≤ c)
    (h : ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
      EmbedsSym d T → ¬ NaturalAlternating T → ¬ ProjectiveLinear.{u,0} T →
        Nat.card (MulAut T) ≤ Nat.card T ^ (c-2) ∧ Nat.card (MulAut T) ≤ M ^ c) :
    ComponentBound.{u} d M c := by
  intro T _ _ _ _ hd b hb
  have hp : 0 < b := lt_of_lt_of_le (by decide) hb.two_le
  have known (hw : NaturalAlternating T ∨ ProjectiveLinear.{u,0} T)
      (a : ℕ) (ha : EmbedsSym a T) : 4 * outerMax T ≤ a ^ c := by
    have h2 := ha.two_le
    have hpos : 0 < a := by omega
    have hl : outerMax T ≤ a^24 := by
      rcases hw with hn|hn
      · exact (outerMax_alternating hn).trans (h2.trans (Nat.le_self_pow (by decide) _))
      exact (outerMax_order T).trans (hn.outer ha)
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left h2 2) hl).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right hpos hc)
  by_cases hw : NaturalAlternating T ∨ ProjectiveLinear.{u,0} T
  · exact ⟨known hw _ regular,Or.inl (known hw _ hb)⟩
  obtain ⟨h₁,h₂⟩ := h T hd (not_or.mp hw).1 (not_or.mp hw).2
  refine ⟨?_,Or.inr h₂⟩
  have ht := Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (inner T))
  have hu : 2 ≤ Nat.card T := Finite.one_lt_card
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hu 2)
    ((outerMax_order T).trans (ht.trans h₁))).trans
    (by rw [← pow_add,Nat.add_sub_of_le (by omega)])

theorem SmallPresentations.componentBound (hM : 0 < M) (h : SmallPresentations.{u} d M k r) :
    ComponentBound.{u} d M (26+r+k*r) := by
  apply ComponentBound.of_aut (by omega)
  intro T _ _ _ _ hd ha hp
  obtain ⟨ht,s,hs,hl⟩ := h T hd ha hp
  have hu := aut_generators s hs hl
  exact ⟨hu.trans (Nat.pow_le_pow_right Nat.card_pos (by omega)),
    hu.trans ((Nat.pow_le_pow_left ht _).trans (by
      rw [← pow_mul]; exact Nat.pow_le_pow_right hM (by omega)))⟩

end GI.Simple
