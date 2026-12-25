module

public import GITheory.Table.Fixed.Sections
public import GITheory.Group.Services.Search.Quotient

@[expose] public section

/-!
# The two types of normal layers

If a simple subnormal element normally generates an abelian layer,
then the whole layer has prime exponent. In the perfect case the
normal closure is already a chief factor.
-/

namespace GI.Faithful.Layer

open GI.Service GI.Tables.Fixed

variable {G : Type} [Group G] {V : Subgroup G}

def Elementary (V : Type) [Group V] : Prop :=
  IsMulCommutative V ∧ ∃ p : ℕ, p.Prime ∧ ∀ x : V, x ^ p = 1

def Kind (V : Subgroup G) [V.Normal] : Prop :=
  (Elementary V ∧ ∃ a : V, Component.Spans a) ∨ (Group.IsPerfect V ∧ MinimalNormal V)

def Large (G : Type) [Group G] (cap : ℕ) : Prop :=
  ∃ V : Subgroup G, ∃ _ : V.Normal, cap < Nat.card V ∧ Kind V

theorem exponent_of_spans [hn : V.Normal] (hc : IsMulCommutative V) (v : V)
    (hv : Component.Spans v) (p : ℕ) (hp : v ^ p = 1) :
    ∀ x : V, x ^ p = 1 := by
  let N : Subgroup G := {
    carrier := {x | x ∈ V ∧ x ^ p = 1}
    one_mem' := ⟨V.one_mem,one_pow _⟩
    mul_mem' := by
      rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
      have he : Commute a b :=
        congrArg Subtype.val (isMulCommutative_iff.mp hc ⟨a,ha⟩ ⟨b,hb⟩)
      exact ⟨V.mul_mem ha hb,by rw [he.mul_pow,ea,eb,one_mul]⟩
    inv_mem' := by
      rintro a ⟨ha,ea⟩
      exact ⟨V.inv_mem ha,by rw [inv_pow,ea,inv_one]⟩ }
  have hN : N.Normal := by
    constructor
    rintro n ⟨ha,ea⟩ g
    exact ⟨hn.conj_mem _ ha _,by rw [conj_pow,ea,mul_one,mul_inv_cancel]⟩
  have hle := hv N hN ⟨v.property,congrArg Subtype.val hp⟩
  exact fun x => Subtype.ext (hle x.property).2

theorem classify [V.Normal] [Finite G] (v : V) (hs : SimpleAt v) (hv : Component.Spans v)
    (h : IsMulCommutative V ∨ Group.IsPerfect V) : Kind V := by
  obtain ⟨hne,A,hA,ha,hvA⟩ := hs
  rcases h with hc|hf
  · let _ : CommGroup V :=
      { (inferInstance : Group V) with mul_comm := isMulCommutative_iff.mp hc }
    refine Or.inl ⟨⟨hc,Nat.card A,IsSimpleGroup.prime_card,
      exponent_of_spans hc v hv _ ?_⟩,v,hv⟩
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨v,hvA⟩ : A)))
  exact Or.inr ⟨hf,Component.minimal _ hne hv hA hvA⟩

end GI.Faithful.Layer
