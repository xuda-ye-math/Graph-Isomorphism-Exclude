module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Radical

@[expose] public section

/-!
# Lists of subspaces at one center

A finite list of subspaces of one center space is carried to a second list
by a row unit when every position matches. All such units form one coset of
the unit group of the algebra preserving the source list, and a witness
conjugates this algebra onto the algebra of the target list. The direct sum
of the list in separate copies is carried by the diagonal map exactly when
all positions match. The algebra of a list with a nonzero proper member is
proper. For a linear leaf with nonzero radical, the algebra preserving its
radical image is proper and contains the leaf algebra.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

section Lists

variable {K P T : Type*} [Field K] [AddCommGroup P] [Module K P]

/-- The algebra of row endomorphisms preserving every subspace of a list. -/
def listAlgebra (L : T → Submodule K P) : Subalgebra K (RowEnd K P) where
  carrier := {a | ∀ t, ∀ v ∈ L t, a.unop v ∈ L t}
  mul_mem' {a b} ha hb t v hv := by
    rw [row_mul]
    exact hb t _ (ha t v hv)
  one_mem' _ _ hv := hv
  add_mem' {a b} ha hb t v hv := (L t).add_mem (ha t v hv) (hb t v hv)
  zero_mem' t _ _ := (L t).zero_mem
  algebraMap_mem' r t v hv := (L t).smul_mem r hv

theorem mem_listAlgebra {L : T → Submodule K P} {a : RowEnd K P} :
    a ∈ listAlgebra L ↔ ∀ t, ∀ v ∈ L t, a.unop v ∈ L t := Iff.rfl

/-- The unit `s` carries every member of `L` onto the member of `L'` at the same position. -/
def Carries (L L' : T → Submodule K P) (s : (RowEnd K P)ˣ) : Prop :=
  ∀ t v, v ∈ L t ↔ s.val.unop v ∈ L' t

theorem mem_of_carries {L : T → Submodule K P} {u : (RowEnd K P)ˣ} (h : Carries L L u) :
    u.val ∈ listAlgebra L := fun t v hv => (h t v).mp hv

theorem Carries.mul {L L' L'' : T → Submodule K P} {s s' : (RowEnd K P)ˣ}
    (h : Carries L L' s) (h' : Carries L' L'' s') : Carries L L'' (s * s') := fun t v => by
  rw [Units.val_mul, row_mul]
  exact (h t v).trans (h' t _)

theorem Carries.inv {L L' : T → Submodule K P} {s : (RowEnd K P)ˣ} (h : Carries L L' s) :
    Carries L' L s⁻¹ := fun t v => by
  rw [h t ((s⁻¹).val.unop v), ← row_mul, Units.inv_mul, row_one]

/-- A witness conjugates the algebra of the source list onto that of the target list. -/
theorem conj_mem_iff {L L' : T → Submodule K P} {s : (RowEnd K P)ˣ} (h : Carries L L' s)
    (a : RowEnd K P) : a ∈ listAlgebra L ↔ (s⁻¹).val * a * s.val ∈ listAlgebra L' := by
  constructor
  · intro ha t v hv
    rw [row_mul, row_mul]
    exact (h t _).mp (ha t _ ((h.inv t v).mp hv))
  · intro ha t v hv
    have e := ha t _ ((h t v).mp hv)
    rw [row_mul, row_mul, ← row_mul s.val, Units.mul_inv, row_one] at e
    exact (h t _).mpr e

/-- The direct sum of a list in separate copies of the space. -/
def listSum (L : T → Submodule K P) : Submodule K (T → P) := Submodule.pi Set.univ L

/-- The diagonal map carries the direct sum exactly when all positions match. -/
theorem carries_iff_sum (L L' : T → Submodule K P) (s : (RowEnd K P)ˣ) :
    Carries L L' s ↔
      ∀ w : T → P, w ∈ listSum L ↔ (fun t => s.val.unop (w t)) ∈ listSum L' := by
  classical
  constructor
  · intro h w
    simp only [listSum, Submodule.mem_pi, Set.mem_univ, forall_true_left]
    exact forall_congr' fun t => h t (w t)
  · intro h t v
    have single : ∀ (M : T → Submodule K P) (f : P →ₗ[K] P),
        (fun t' => f ((Pi.single t v : T → P) t')) ∈ listSum M ↔ f v ∈ M t := by
      intro M f
      simp only [listSum, Submodule.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro e
        simpa using e t
      · intro e t'
        by_cases ht : t' = t
        · subst ht
          simpa using e
        · rw [Pi.single_eq_of_ne ht, map_zero]
          exact (M t').zero_mem
    have e := h (Pi.single t v)
    rw [single L' s.val.unop] at e
    rw [← e]
    exact (single L LinearMap.id).symm

variable [Finite P]

private theorem finite_rowEnd : Finite (RowEnd K P) :=
  Finite.of_injective (fun f : RowEnd K P => (f.unop : P → P))
    (fun _ _ h => unop_injective (LinearMap.ext (congrFun h)))

/-- A unit of the list algebra carries the list onto itself. -/
theorem carries_of_mem {L : T → Submodule K P} {u : (RowEnd K P)ˣ}
    (h : u.val ∈ listAlgebra L) : Carries L L u := by
  have := finite_rowEnd (K := K) (P := P)
  have : Finite (listAlgebra L) := Finite.of_injective Subtype.val Subtype.val_injective
  have hi := Projection.inverse_mem (listAlgebra L) h
  intro t v
  refine ⟨h t v, fun hv => ?_⟩
  have e := hi t _ hv
  rwa [← row_mul, Units.mul_inv, row_one] at e

/-- The units carrying `L` onto `L'` form one coset of the units of the list algebra. -/
theorem carries_iff {L L' : T → Submodule K P} {s₀ s : (RowEnd K P)ˣ}
    (h₀ : Carries L L' s₀) : Carries L L' s ↔ (s * s₀⁻¹).val ∈ listAlgebra L :=
  ⟨fun h => mem_of_carries (h.mul h₀.inv), fun h => by
    simpa only [inv_mul_cancel_right] using (carries_of_mem h).mul h₀⟩

end Lists

section Centers

variable {F G I Z T : Type} [Field F] [Group G] [Finite F]
    {B : CenterData F G I}

/-- A list containing a nonzero proper subspace has a proper algebra. -/
theorem listAlgebra_ne_top {i : I} {L : T → Submodule (B.K i) (B.P i)} {t : T}
    (h0 : L t ≠ ⊥) (h1 : L t ≠ ⊤) : listAlgebra L ≠ ⊤ := by
  obtain ⟨S, hS⟩ := B.exists_not_preserving h0 h1
  intro e
  exact hS ((e ▸ Algebra.mem_top : S ∈ listAlgebra L) t)

variable {σ : RightAction G Z} {c : Z → I} (Λ : LinearLeaves B σ c)

/-- The leaf algebra preserves its own radical image. -/
theorem sub_preserves_radImage (z : Z) {k : B.CornerRing (c z)} (hk : k ∈ Λ.sub z) :
    ∀ v ∈ radImage Λ z, k.unop v ∈ radImage Λ z := by
  intro v hv
  refine Submodule.iSup_induction _ (motive := fun v => k.unop v ∈ radImage Λ z) hv ?_ ?_ ?_
  · rintro r _ ⟨w, rfl⟩
    have hr : r.val * ⟨k, hk⟩ ∈ Ring.jacobson (Λ.sub z) :=
      Ideal.mul_mem_right _ _ r.property
    exact mem_idealImage_of_mem Λ hr w
  · rw [map_zero]
    exact zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy

/-- The algebra preserving the radical image of one leaf. -/
def radAlgebra (z : Z) : Subalgebra (B.K (c z)) (B.CornerRing (c z)) :=
  listAlgebra (fun _ : Unit => radImage Λ z)

theorem sub_le_radAlgebra (z : Z) : Λ.sub z ≤ radAlgebra Λ z :=
  fun _ hk _ => sub_preserves_radImage Λ z hk

theorem radAlgebra_ne_top (z : Z) (h : Ring.jacobson (Λ.sub z) ≠ ⊥) :
    radAlgebra Λ z ≠ ⊤ :=
  listAlgebra_ne_top (t := ()) (idealImage_ne_bot Λ h) (radImage_ne_top Λ z)

end Centers

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
