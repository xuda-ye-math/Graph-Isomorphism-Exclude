module

public import GITheory.Group.Height.Outer.PSp.Recognize.Radical
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-!
# Incidences between conjugates and isotropic frames

Count conjugates whose radical contains a fixed frame. A candidate
additional vector has at least as many completions as a chosen one,
by transitivity of the pointwise stabilizer on frame extensions.
-/

namespace GI.Height.OuterBudget.Symp.Recognize

open GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}

open Module Submodule


theorem count_pairs {A B : Type*} [Finite A] [Finite B] (r : A → B → Prop)
    {m n : ℕ} (hl : ∀ a, m ≤ Nat.card {b // r a b})
    (hr : ∀ b, Nat.card {a // r a b} ≤ n) :
    Nat.card A * m ≤ Nat.card B * n := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← Finset.card_univ,← Finset.card_univ]
  apply Finset.card_mul_le_card_mul r
  · intro a _
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.bipartiteAbove] using hl a
  intro b _
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.bipartiteBelow] using hr b

variable {g : Sp ℓ} {W U : Submodule F (E × E)} {z : E × E}

abbrev extendsBy (W : Submodule F (E × E)) (z : E × E) := W ⊔ Submodule.span F {z}

abbrev candidates (g : Sp ℓ) (W : Submodule F (E × E)) :=
  {a : Sp ℓ // IsConj g a ∧ W ≤ radical a}

noncomputable def count (g : Sp ℓ) (W : Submodule F (E × E)) : ℕ := Nat.card (candidates g W)

abbrev outside (U W : Submodule F (E × E)) := {v : E × E // v ∈ U ∧ v ∉ W}

theorem positive (hW : W ≤ radical g) [Finite (Sp ℓ)] : 0 < count g W :=
  Nat.card_pos_iff.mpr ⟨⟨⟨g,IsConj.refl _,hW⟩⟩,inferInstance⟩

theorem count_zero (g : Sp ℓ) : count g ⊥ = Nat.card {a : Sp ℓ // IsConj g a} := by
  simp [count,candidates]

variable [Module.Finite F E] [Finite E]

theorem outside_card (hu : W ≤ U) :
    Nat.card (outside U W) = Nat.card F ^ finrank F U - Nat.card F ^ finrank F W := by
  change Nat.card ↥((U : Set (E × E)) \ (W : Set (E × E))) = _
  rw [Nat.card_coe_set_eq,Set.ncard_sdiff (show (W : Set (E × E)) ⊆ U from hu),
    ← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact congrArg₂ Nat.sub (Module.natCard_eq_pow_finrank (K := F) (V := U))
    (Module.natCard_eq_pow_finrank (K := F) (V := W))

omit [Finite E] in
theorem through (hℓ : ℓ 1 = 1) (hz : z ∈ perp ℓ W) (hz' : z ∉ W)
    (x : outside (perp ℓ W) W) [Finite (Sp ℓ)] :
    count g (extendsBy W z) ≤
      Nat.card {a : candidates g W // x.val ∈ radical a.val} := by
  obtain ⟨k,hk,he⟩ := send hℓ hz hz' x.property.1 x.property.2
  let f (a : candidates g (extendsBy W z)) :
      {b : candidates g W // x.val ∈ radical b.val} := by
    let b := k * a.val * k⁻¹
    have hb : k * a.val = b * k := (mul_inv_eq_iff_eq_mul.mp rfl)
    have ha := sup_le_iff.mp a.property.2
    refine ⟨⟨b,a.property.1.trans (isConj_iff.mpr ⟨k,rfl⟩),fun v hv => ?_⟩,?_⟩
    · exact hk v hv ▸ transport k hb (ha.1 hv)
    exact he ▸ transport k hb (ha.2 (Submodule.subset_span (Set.mem_singleton z)))
  apply Nat.card_le_card_of_injective f
  intro a b h
  have ht : k * a.val * k⁻¹ = k * b.val * k⁻¹ := congrArg (fun t => t.val.val) h
  exact Subtype.ext (mul_left_cancel (mul_right_cancel ht))

theorem incidence [Finite (Sp ℓ)] (hℓ : ℓ 1 = 1) (hw : W ≤ radical g)
    (hz : z ∈ radical g) (hz' : z ∉ W) :
    (Nat.card F ^ (2 * finrank F E - finrank F W) - Nat.card F ^ finrank F W) *
      count g (extendsBy W z) ≤
    count g W * (Nat.card F ^ finrank F (radical g) - Nat.card F ^ finrank F W) := by
  have hi : radical g ≤ perp ℓ W := fun _ hv =>
    mem_perp.mpr fun x hx => mem_perp.mp (radical_perp hv) x (hw hx)
  rw [← perp_rank hℓ W,← outside_card (hw.trans hi)]
  apply count_pairs (A := outside (perp ℓ W) W) (B := candidates g W)
    (fun x a => x.val ∈ radical a.val) (fun x => through (g := g) hℓ (hi hz) hz' x)
  intro a
  rw [← conjugate_rank a.property.1,← outside_card a.property.2]
  refine Nat.card_le_card_of_injective
    (fun x => ⟨x.val.val,x.property,x.val.property.2⟩) ?_
  exact fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun t : outside (radical a.val) W => t.val) he))

end GI.Height.OuterBudget.Symp.Recognize
