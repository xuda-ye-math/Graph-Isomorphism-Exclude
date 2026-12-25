module

public import GITheory.Group.Height.Outer.Wilson.Support.All
public import GITheory.Group.Height.Outer.Wilson.Kernel.Fixed
public import GITheory.Group.Height.Outer.Wilson.Cover.Center
public import GITheory.Group.Wilson.Action.Triangular.Sylow
public import GITheory.Group.Height.Outer.Geck.Bruhat.Automorphism

@[expose] public section

/-!
# Recognition of the opposite root groups in the large Ree model

The commutator interval bounds allow the torus-fixed-point argument
on each side. The Bruhat decomposition identifies the normalizer, and
preserving the resulting positive and torus pair forces preservation
of the unique opposite.
-/

namespace GI.Wilson

open GI.Height.OuterBudget.Opposite

variable {F : Type*} [Field F] [CharP F 2] [Finite F] {τ : F ≃+* F}
    (hτ : Twist τ) (hq : 4 ≤ Nat.card F)

include hq in
theorem distinct_character (i j : Fin 16) (hs : i.val < 8 ↔ j.val < 8) (hne : i ≠ j) :
    ∃ h, (rootData hτ).χ i h = 1 ∧ (rootData hτ).χ j h ≠ 1 := by
  obtain ⟨c,hc⟩ := Chevalley.Root.sq_ne hq
  obtain ⟨h,hi,hj⟩ := rootData_pair hτ i j hs hne 1 (c^2)
  refine ⟨h,hi,?_⟩
  rw [hj]
  exact fun he => hc (by rw [← Units.val_pow_eq_pow_val,he,Units.val_one])

include hq in
theorem positive_side : (rootData hτ).Side (fun i => i.val < 8) (positive hτ) where
  gen := rfl
  sep i j hi hj := distinct_character hτ hq i j (by omega)
  comm := comm_positive hτ

include hq in
theorem negative_side : (rootData hτ).Side (fun i => ¬ i.val < 8) (negative hτ) where
  gen := by simp only [not_lt,negative]
  sep i j hi hj := distinct_character hτ hq i j (by omega)
  comm := comm_negative hτ

include hq in
theorem positive_fixed (u : group τ) (hu : u ∈ positive hτ)
    (hc : ∀ t ∈ H τ, t*u = u*t) : u = 1 := by
  let _ := finite (group τ)
  refine (positive_side hτ hq).centralizer ?_ u hu hc
  intro i _
  obtain ⟨c,hc⟩ := Chevalley.Root.sq_ne hq
  obtain ⟨t,ht⟩ := (rootData hτ).onto i (c^2)
  refine ⟨t,?_⟩
  rw [ht]
  exact fun he => hc (by rw [← Units.val_pow_eq_pow_val,he,Units.val_one])

theorem positive_normalizer :
    Subgroup.normalizer (positive hτ : Set (group τ)) = positive hτ ⊔ H τ :=
  datum_normalizer hτ (bruhat_laws hτ) (datum_generated hτ)

theorem positive_sylow : ∃ S : Sylow 2 (group τ), S.toSubgroup = positive hτ :=
  datum_sylow hτ (bruhat_laws hτ) (datum_generated hτ)

theorem pair_onto : Function.Surjective (project (positive hτ) (H τ)) :=
  datum_pair_onto hτ (bruhat_laws hτ) (datum_generated hτ)

include hτ hq in
theorem trivial_center : Subgroup.center (group τ) = ⊥ :=
  center_eq_bot hτ (positive_normalizer hτ) (positive_fixed hτ hq)

include hq in
theorem opposite_preserved (a : pair (positive hτ) (H τ)) :
    (negative hτ).map a.val.toMonoidHom = negative hτ := by
  let _ := H_abelian τ
  have ha := (mem_pair _ _ _).mp a.property
  rw [← datum_opposite_eq_negative hτ]
  exact (datum hτ).map_opposite (bruhat_laws hτ) (datum_separated hτ)
    (fun _ hx _ hy => setLike_mul_comm (show _ ∈ H τ from hx) hy)
    (positive_fixed hτ hq) (datum_opposite hτ) (datum_opposite_disjoint hτ)
    a.val ha.1 ha.2 (datum_generated hτ)

theorem roots_generate : (⨆ i, X hτ i) = ⊤ := by
  apply top_unique
  rw [← simple_generate hτ]
  exact sup_le (sup_le (sup_le (le_iSup _ 0) (le_iSup _ 7)) (le_iSup _ 8)) (le_iSup _ 15)

end GI.Wilson
