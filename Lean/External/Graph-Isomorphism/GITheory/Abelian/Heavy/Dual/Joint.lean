module

public import GITheory.Abelian.Heavy.Dual.Simple
public import GITheory.Abelian.Heavy.Dual.Translate

@[expose] public section

/-!
# Passing from two commuting normal subgroups to the joint action

Choose a simple submodule for the product of the two groups. They
need not act faithfully on this submodule. Their image orders there
control the global orders by the same power.
-/

namespace GI.Abelian.Heavy.Dual

open GI.Linear GI.Linear.Radical Subgroup

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Finite V]
    {H : Subgroup (V ≃ₗ[F] V)} {A B : Subgroup H} {U : Submodule F V}


theorem binary {X Y : Type*} [Group X] [Group Y] [Nontrivial V]
    (σ : X →* (V ≃ₗ[F] V)) (τ : Y →* (V ≃ₗ[F] V))
    (hc : ∀ a b x, σ a (τ b x) = τ b (σ a x))
    (hi : ∀ T : Submodule F V, (∀ a, ∀ x ∈ T, σ a x ∈ T) →
      (∀ b, ∀ x ∈ T, τ b x ∈ T) → T = ⊥ ∨ T = ⊤) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ Nat.card σ.range ^ r ≤ Nat.card V ^ s ∧
      Nat.card τ.range ^ s ≤ Nat.card V ^ r := by
  let f : Bool → X × Y →* (V ≃ₗ[F] V) :=
    fun i => if i then τ.comp (MonoidHom.snd X Y) else σ.comp (MonoidHom.fst X Y)
  have hpair : Family.Commuting (G := fun _ => X × Y) Finset.univ f := by
    intro i _ j _ hne
    cases i <;> cases j
    · exact (hne rfl).elim
    · exact fun a b => hc a.1 b.2
    · exact fun b a x => (hc a.1 b.2 x).symm
    · exact (hne rfl).elim
  have hs : Family.Simple (G := fun _ => X × Y) Finset.univ f :=
    fun T hT => hi T (fun a => hT false (Finset.mem_univ _) (a,1))
      (fun b => hT true (Finset.mem_univ _) (1,b))
  have h₁ : (f false).range = σ.range := by
    ext a
    exact ⟨fun ⟨g,h⟩ => ⟨g.1,h⟩, fun ⟨g,h⟩ => ⟨(g,1),h⟩⟩
  have h₂ : (f true).range = τ.range := by
    ext b
    exact ⟨fun ⟨g,h⟩ => ⟨g.2,h⟩, fun ⟨g,h⟩ => ⟨(1,g),h⟩⟩
  rw [← h₁,← h₂]
  exact pair hs hpair (Finset.mem_univ false) (Finset.mem_univ true) (by decide)

/-- The restrictions to a simple module for the joint action. -/
theorem joint [A.Normal] (hc : B ≤ centralizer (A : Set H))
    (hu : Minimal (· ∈ irreps (A ⊔ B)) U) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧
      order (stable_of_le hu.prop.1 (show A ≤ A ⊔ B from le_sup_left)) ^ r ≤ Nat.card U ^ s ∧
      order (stable_of_le hu.prop.1 (show B ≤ A ⊔ B from le_sup_right)) ^ s ≤ Nat.card U ^ r := by
  have := Submodule.nontrivial_iff_ne_bot.mpr hu.prop.2
  have hA := stable_of_le hu.prop.1 (show A ≤ A ⊔ B from le_sup_left)
  have hB := stable_of_le hu.prop.1 (show B ≤ A ⊔ B from le_sup_right)
  unfold order
  rw [index_ker,index_ker]
  apply binary (hA.restrict ()) (hB.restrict ())
  · intro a b x
    apply Subtype.ext
    rw [hA.restrict_apply (Finset.mem_univ ()),hB.restrict_apply (Finset.mem_univ ()),
      hB.restrict_apply (Finset.mem_univ ()),hA.restrict_apply (Finset.mem_univ ())]
    have he := mem_centralizer_iff.mp (hc b.property) a.val a.property
    exact congrArg (fun g : H => g.val x.val) he
  intro T hS hT
  apply (Radical.irreducible hu).invariant T
  rintro ⟨g,hg⟩ x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp hg
  have he : hu.prop.1.restrict () ⟨a*b,hg⟩ x =
      hA.restrict () ⟨a,ha⟩ (hB.restrict () ⟨b,hb⟩ x) := by
    apply Subtype.ext
    rw [hu.prop.1.restrict_apply (Finset.mem_univ ()),hA.restrict_apply (Finset.mem_univ ()),
      hB.restrict_apply (Finset.mem_univ ())]
    rfl
  rw [he]
  exact hS _ _ (hT _ _ hx)

theorem lift_power {x y m n t r s : ℕ} (hx : x ≤ m ^ t) (hy : y = n ^ t) (h : m ^ r ≤ n ^ s) :
    x ^ r ≤ y ^ s := by
  refine (Nat.pow_le_pow_left hx r).trans ?_
  rw [hy,← pow_mul,← pow_mul,mul_comm t r,mul_comm t s,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left h t

/-- Reciprocal exponents for commuting normal subgroups of an irreducible linear group. -/
theorem commuting [Finite F] (hi : Irreducible H.subtype) [A.Normal] [B.Normal]
    (hc : B ≤ centralizer (A : Set H)) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ Nat.card A ^ r ≤ Nat.card V ^ s ∧
      Nat.card B ^ s ≤ Nat.card V ^ r := by
  have := hi.nontrivial
  obtain ⟨U,hu⟩ := (Set.toFinite (irreps (A ⊔ B))).exists_minimal
    ⟨⊤,fun _ _ _ _ _ => Submodule.mem_top,top_ne_bot⟩
  obtain ⟨r,s,hr,hs,hA,hB⟩ := joint hc hu
  obtain ⟨t,_,he,h⟩ := translates hi hu
  exact ⟨r,s,hr,hs,lift_power (h A le_sup_left) he hA,lift_power (h B le_sup_right) he hB⟩

end GI.Abelian.Heavy.Dual
