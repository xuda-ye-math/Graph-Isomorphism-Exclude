module
public import Mathlib.RingTheory.SimpleRing.Congr

public import GITheory.Auxiliary.Radical.Diagonal.Product
public import GITheory.Auxiliary.Radical.Obstruction
public import GITheory.Auxiliary.Residue.Center
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Center closure of subalgebras in a finite simple corner

Passing from a subalgebra to its span over the corner center preserves
multiplication and commutes with algebra equivalences. When this center
closure is the whole simple corner, the subalgebra itself is simple,
its center is a finite subfield of the corner center, and it is uniquely
determined among larger subalgebras sharing the same central elements.
Consequently, two unequal full-spanning subalgebras with the same center
cardinality have proper center closure of their intersection.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Subfields

open GI.FiniteAlgebra GI.Auxiliary.Radical GI.Auxiliary.Residue

section Closure

variable {F A B : Type*} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]

/-- The submodule spanned by products of central elements and elements of `E`. -/
def centerSpan (E : Subalgebra F A) : Submodule F A :=
  (Subalgebra.center F A).toSubmodule * E.toSubmodule

theorem centerSpan_mul_mem (E : Subalgebra F A) {x y : A}
    (hx : x ∈ centerSpan E) (hy : y ∈ centerSpan E) : x * y ∈ centerSpan E := by
  refine Submodule.mul_induction_on (C := fun u => u * y ∈ centerSpan E) hx ?_ ?_
  · intro z₁ hz₁ e₁ he₁
    refine Submodule.mul_induction_on (C := fun v => (z₁ * e₁) * v ∈ centerSpan E) hy ?_ ?_
    · intro z₂ hz₂ e₂ he₂
      have hc : e₁ * z₂ = z₂ * e₁ := (Subalgebra.mem_center_iff (R := F)).mp hz₂ e₁
      have heq : (z₁ * e₁) * (z₂ * e₂) = (z₁ * z₂) * (e₁ * e₂) := by
        rw [mul_assoc, ← mul_assoc e₁ z₂ e₂, hc, mul_assoc z₂ e₁ e₂, ← mul_assoc]
      rw [heq]
      exact Submodule.mul_mem_mul ((Subalgebra.center F A).mul_mem hz₁ hz₂) (E.mul_mem he₁ he₂)
    · intro v₁ v₂ hv₁ hv₂
      rw [mul_add]
      exact (centerSpan E).add_mem hv₁ hv₂
  · intro u₁ u₂ hu₁ hu₂
    rw [add_mul]
    exact (centerSpan E).add_mem hu₁ hu₂

/-- The smallest subalgebra containing `E` and the center of `A`. -/
def centerClosure (E : Subalgebra F A) : Subalgebra F A where
  toSubsemiring :=
    { carrier := (centerSpan E : Set A)
      mul_mem' := centerSpan_mul_mem E
      one_mem' := by
        have h : (1 : A) * 1 ∈ centerSpan E :=
          Submodule.mul_mem_mul (Subalgebra.center F A).one_mem E.one_mem
        rwa [one_mul] at h
      add_mem' := (centerSpan E).add_mem
      zero_mem' := (centerSpan E).zero_mem }
  algebraMap_mem' r := by
    have h : algebraMap F A r * 1 ∈ centerSpan E :=
      Submodule.mul_mem_mul ((Subalgebra.center F A).algebraMap_mem r) E.one_mem
    rwa [mul_one] at h

theorem centerClosure_toSubmodule (E : Subalgebra F A) :
    (centerClosure E).toSubmodule = (Subalgebra.center F A).toSubmodule * E.toSubmodule := rfl

theorem mem_centerClosure_iff (E : Subalgebra F A) {x : A} :
    x ∈ centerClosure E ↔ x ∈ (Subalgebra.center F A).toSubmodule * E.toSubmodule := Iff.rfl

theorem le_centerClosure (E : Subalgebra F A) : E ≤ centerClosure E := by
  intro e he
  have h : (1 : A) * e ∈ centerSpan E :=
    Submodule.mul_mem_mul (Subalgebra.center F A).one_mem he
  rwa [one_mul] at h

theorem center_le_centerClosure (E : Subalgebra F A) :
    Subalgebra.center F A ≤ centerClosure E := by
  intro z hz
  have h : z * 1 ∈ centerSpan E := Submodule.mul_mem_mul hz E.one_mem
  rwa [mul_one] at h

theorem centerClosure_le {E C : Subalgebra F A} (hE : E ≤ C)
    (hZ : Subalgebra.center F A ≤ C) : centerClosure E ≤ C := by
  change (centerClosure E).toSubmodule ≤ C.toSubmodule
  rw [centerClosure_toSubmodule, Submodule.mul_le]
  intro z hz e he
  exact C.mul_mem (hZ hz) (hE he)

theorem centerClosure_mono {E₁ E₂ : Subalgebra F A} (h : E₁ ≤ E₂) :
    centerClosure E₁ ≤ centerClosure E₂ :=
  centerClosure_le (h.trans (le_centerClosure E₂)) (center_le_centerClosure E₂)

theorem centerClosure_eq_self {E : Subalgebra F A} (hZ : Subalgebra.center F A ≤ E) :
    centerClosure E = E :=
  le_antisymm (centerClosure_le le_rfl hZ) (le_centerClosure E)

theorem centerClosure_idem (E : Subalgebra F A) :
    centerClosure (centerClosure E) = centerClosure E :=
  centerClosure_eq_self (center_le_centerClosure E)

theorem mem_center_map_iff (e : A ≃ₐ[F] B) (x : A) :
    e x ∈ Subalgebra.center F B ↔ x ∈ Subalgebra.center F A := by
  rw [Subalgebra.mem_center_iff, Subalgebra.mem_center_iff]
  constructor
  · intro h a
    apply e.injective
    rw [map_mul, map_mul]
    exact h (e a)
  · intro h b
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [← map_mul, ← map_mul, h a]

theorem map_center (e : A ≃ₐ[F] B) :
    (Subalgebra.center F A).map e.toAlgHom = Subalgebra.center F B := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  constructor
  · rintro ⟨x, hx, hxe⟩
    have hxa : x = a := e.injective hxe
    subst hxa
    exact (mem_center_map_iff e x).mpr hx
  · intro h
    exact ⟨a, (mem_center_map_iff e a).mp h, rfl⟩

theorem map_centerClosure (e : A ≃ₐ[F] B) (E : Subalgebra F A) :
    (centerClosure E).map e.toAlgHom = centerClosure (E.map e.toAlgHom) := by
  apply le_antisymm
  · rw [Subalgebra.map_le]
    refine centerClosure_le ?_ ?_
    · intro x hx
      exact le_centerClosure (E.map e.toAlgHom) ⟨x, hx, rfl⟩
    · intro z hz
      exact center_le_centerClosure (E.map e.toAlgHom) ((mem_center_map_iff e z).mpr hz)
  · refine centerClosure_le (Subalgebra.map_mono (le_centerClosure E)) ?_
    rw [← map_center e]
    exact Subalgebra.map_mono (center_le_centerClosure E)

theorem centerClosure_map_eq_top_iff (e : A ≃ₐ[F] B) (E : Subalgebra F A) :
    centerClosure (E.map e.toAlgHom) = ⊤ ↔ centerClosure E = ⊤ := by
  rw [← map_centerClosure e E]
  constructor
  · intro h
    apply top_unique
    intro a _
    have ha : e a ∈ (centerClosure E).map e.toAlgHom := h.symm ▸ Algebra.mem_top
    obtain ⟨x, hx, hxe⟩ := ha
    exact (e.injective hxe) ▸ hx
  · intro h
    apply top_unique
    intro b _
    obtain ⟨a, rfl⟩ := e.surjective b
    exact ⟨a, h.symm ▸ Algebra.mem_top, rfl⟩

/-- Inner conjugation by a unit as an algebra equivalence. -/
def conjAlgEquiv (u : Aˣ) : A ≃ₐ[F] A where
  toFun x := u.val * x * (u⁻¹).val
  invFun x := (u⁻¹).val * x * u.val
  left_inv x := by
    dsimp only
    rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]
  right_inv x := by
    dsimp only
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]
  map_mul' x y := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_add' x y := by
    rw [mul_add, add_mul]
  commutes' r := by
    rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

@[simp] theorem conjAlgEquiv_apply (u : Aˣ) (x : A) :
    conjAlgEquiv (F := F) u x = u.val * x * (u⁻¹).val := rfl

theorem mem_center_of_commute {E : Subalgebra F A} (hspan : centerClosure E = ⊤)
    {c : A} (hc : ∀ e ∈ E, c * e = e * c) : c ∈ Subalgebra.center F A := by
  rw [Subalgebra.mem_center_iff]
  intro a
  have ha : a ∈ (Subalgebra.center F A).toSubmodule * E.toSubmodule :=
    (mem_centerClosure_iff E).mp (hspan.symm ▸ Algebra.mem_top)
  refine Submodule.mul_induction_on (C := fun u => u * c = c * u) ha ?_ ?_
  · intro z hz e he
    have hcz : z * c = c * z := ((Subalgebra.mem_center_iff (R := F)).mp hz c).symm
    calc
      (z * e) * c = z * (e * c) := mul_assoc z e c
      _ = z * (c * e) := by rw [hc e he]
      _ = (z * c) * e := (mul_assoc z c e).symm
      _ = (c * z) * e := by rw [hcz]
      _ = c * (z * e) := mul_assoc c z e
  · intro u₁ u₂ h₁ h₂
    rw [add_mul, mul_add, h₁, h₂]

theorem center_eq_inter_center {E : Subalgebra F A} (hspan : centerClosure E = ⊤) :
    ∀ x : E, x ∈ Subalgebra.center F E ↔ x.val ∈ Subalgebra.center F A := by
  intro x
  constructor
  · intro hx
    apply mem_center_of_commute hspan
    intro e he
    exact (congrArg Subtype.val ((Subalgebra.mem_center_iff (R := F)).mp hx ⟨e, he⟩)).symm
  · intro hx
    rw [Subalgebra.mem_center_iff]
    intro y
    exact Subtype.ext ((Subalgebra.mem_center_iff (R := F)).mp hx y.val)

theorem card_center_eq_card_inter {E : Subalgebra F A} (hspan : centerClosure E = ⊤) :
    Nat.card (Subalgebra.center F E) = Nat.card (E ⊓ Subalgebra.center F A : Subalgebra F A) := by
  refine Nat.card_congr
    { toFun := fun x =>
        ⟨x.val.val, x.val.property, (center_eq_inter_center hspan x.val).mp x.property⟩
      invFun := fun x =>
        ⟨⟨x.val, x.property.1⟩,
          (center_eq_inter_center hspan ⟨x.val, x.property.1⟩).mpr x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Sum of `z`-translates of `E` over a finite subset `s` of the center of `A`. -/
def spanOver (E : Subalgebra F A) (s : Finset (Subalgebra.center F A)) : Submodule F A :=
  s.sup fun z => E.toSubmodule.map (LinearMap.mulLeft F z.val)

private theorem mul_left_mem_spanOver (E : Subalgebra F A)
    (s : Finset (Subalgebra.center F A)) {a : A} (ha : a ∈ E) {w : A}
    (hw : w ∈ spanOver E s) : a * w ∈ spanOver E s := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    have h0 : w = 0 := by simpa [spanOver] using hw
    subst h0
    simp [spanOver]
  | insert z s _ ih =>
    rw [spanOver, Finset.sup_insert] at hw ⊢
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    rw [mul_add]
    refine Submodule.add_mem_sup ?_ (ih hv)
    obtain ⟨e, he, rfl⟩ := hu
    refine ⟨a * e, E.mul_mem ha he, ?_⟩
    change z.val * (a * e) = a * (z.val * e)
    rw [← mul_assoc, ← mul_assoc, (Subalgebra.mem_center_iff (R := F)).mp z.property a]

private theorem mul_right_mem_spanOver (E : Subalgebra F A)
    (s : Finset (Subalgebra.center F A)) {w : A} (hw : w ∈ spanOver E s)
    {a : A} (ha : a ∈ E) : w * a ∈ spanOver E s := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    have h0 : w = 0 := by simpa [spanOver] using hw
    subst h0
    simp [spanOver]
  | insert z s _ ih =>
    rw [spanOver, Finset.sup_insert] at hw ⊢
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    rw [add_mul]
    refine Submodule.add_mem_sup ?_ (ih hv)
    obtain ⟨e, he, rfl⟩ := hu
    refine ⟨e * a, E.mul_mem he ha, ?_⟩
    change z.val * (e * a) = (z.val * e) * a
    rw [mul_assoc]

private theorem centerClosure_le_spanOver_univ [Fintype (Subalgebra.center F A)]
    (E : Subalgebra F A) : (centerClosure E).toSubmodule ≤ spanOver E Finset.univ := by
  rw [centerClosure_toSubmodule, Submodule.mul_le]
  intro z hz e he
  have hmem : z * e ∈ E.toSubmodule.map (LinearMap.mulLeft F z) := ⟨e, he, rfl⟩
  exact Finset.le_sup (f := fun c : Subalgebra.center F A =>
    E.toSubmodule.map (LinearMap.mulLeft F c.val)) (Finset.mem_univ ⟨z, hz⟩) hmem

end Closure

section Simple

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [IsSimpleRing A]

theorem center_isUnit {z : A} (hz : z ∈ Subalgebra.center F A) (hne : z ≠ 0) :
    ∃ a ∈ Subalgebra.center F A, a * z = 1 := by
  let I : TwoSidedIdeal A := TwoSidedIdeal.mk' {x | ∃ a : A, a * z = x}
    ⟨0, zero_mul z⟩
    (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, add_mul a b z⟩)
    (by rintro _ ⟨a, rfl⟩; exact ⟨-a, neg_mul a z⟩)
    (by rintro x _ ⟨a, rfl⟩; exact ⟨x * a, mul_assoc x a z⟩)
    (by
      rintro _ y ⟨a, rfl⟩
      refine ⟨a * y, ?_⟩
      rw [mul_assoc, (Subalgebra.mem_center_iff (R := F)).mp hz y, ← mul_assoc])
  have hzI : z ∈ I := ⟨1, by rw [one_mul, sub_zero]⟩
  have h1 : (1 : A) ∈ I := IsSimpleRing.one_mem_of_ne_zero_mem I hne hzI
  obtain ⟨a, ha0⟩ := h1
  have ha : a * z = 1 := by simpa only [sub_zero] using ha0
  have ha' : z * a = 1 := ((Subalgebra.mem_center_iff (R := F)).mp hz a).symm.trans ha
  refine ⟨a, (Subalgebra.mem_center_iff (R := F)).mpr fun b => ?_, ha⟩
  calc
    b * a = (a * z) * (b * a) := by rw [ha, one_mul]
    _ = a * (z * b) * a := by simp only [mul_assoc]
    _ = a * (b * z) * a := by rw [(Subalgebra.mem_center_iff (R := F)).mp hz b]
    _ = a * b * (z * a) := by simp only [mul_assoc]
    _ = a * b := by rw [ha', mul_one]

/-- The center of a simple ring is a field. -/
theorem centerIsField : IsField (Subalgebra.center F A) where
  exists_pair_ne := ⟨1, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩
  mul_comm x y := mul_comm x y
  mul_inv_cancel := by
    intro z hne
    have hval : z.val ≠ 0 := fun h => hne (Subtype.ext h)
    obtain ⟨a, ha, haz⟩ := center_isUnit (F := F) z.property hval
    exact ⟨⟨a, ha⟩,
      Subtype.ext (((Subalgebra.mem_center_iff (R := F)).mp z.property a).symm.trans haz)⟩

/-- Classical field structure on the center of a simple ring. -/
@[instance_reducible]
def centerField : Field (Subalgebra.center F A) :=
  (centerIsField (F := F) (A := A)).toField

theorem center_idempotent_eq_zero_or_one {e : A} (he : IsIdempotentElem e)
    (hc : e ∈ Subalgebra.center F A) : e = 0 ∨ e = 1 := by
  by_cases h0 : e = 0
  · exact Or.inl h0
  · right
    obtain ⟨a, _, hae⟩ := center_isUnit (F := F) hc h0
    calc
      e = 1 * e := (one_mul e).symm
      _ = (a * e) * e := by rw [hae]
      _ = a * (e * e) := mul_assoc a e e
      _ = a * e := by rw [he.eq]
      _ = 1 := hae

variable [Finite A]

theorem jacobson_eq_bot_of_centerClosure_eq_top {E : Subalgebra F A}
    (hspan : centerClosure E = ⊤) : Ring.jacobson E = ⊥ := by
  let _ : IsSemisimpleRing A :=
    IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr isArtinian_of_finite
  by_contra hne
  obtain ⟨x, hx, y, hxy⟩ := Obstruction.not_right E hne
  apply hxy
  have hy : y ∈ (Subalgebra.center F A).toSubmodule * E.toSubmodule :=
    (mem_centerClosure_iff E).mp (hspan.symm ▸ Algebra.mem_top)
  refine Submodule.mul_induction_on (C := fun v => x * v ∈ Obstruction.space E) hy ?_ ?_
  · intro z hz e he
    refine Submodule.mul_induction_on
      (C := fun u => u * (z * e) ∈ Obstruction.space E) hx ?_ ?_
    · intro a _ r hr
      obtain ⟨r', hr', rfl⟩ := hr
      have hre : r' * ⟨e, he⟩ ∈ Ring.jacobson E := Ideal.mul_mem_right ⟨e, he⟩ _ hr'
      have hcomm : r'.val * z = z * r'.val := (Subalgebra.mem_center_iff (R := F)).mp hz r'.val
      have heq : (a * r'.val) * (z * e) = (a * z) * (r' * ⟨e, he⟩).val := by
        calc
          (a * r'.val) * (z * e) = a * (r'.val * z) * e := by simp only [mul_assoc]
          _ = a * (z * r'.val) * e := by rw [hcomm]
          _ = (a * z) * (r'.val * e) := by simp only [mul_assoc]
          _ = (a * z) * (r' * ⟨e, he⟩).val := rfl
      change (a * r'.val) * (z * e) ∈ Obstruction.space E
      rw [heq]
      exact Submodule.mul_mem_mul Submodule.mem_top ⟨r' * ⟨e, he⟩, hre, rfl⟩
    · intro u₁ u₂ h₁ h₂
      rw [add_mul]
      exact (Obstruction.space E).add_mem h₁ h₂
  · intro v₁ v₂ h₁ h₂
    rw [mul_add]
    exact (Obstruction.space E).add_mem h₁ h₂

theorem isSemisimpleRing_of_centerClosure_eq_top {E : Subalgebra F A}
    (hspan : centerClosure E = ⊤) : IsSemisimpleRing E := by
  let _ : IsArtinianRing E := isArtinian_of_finite
  exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
    (jacobson_eq_bot_of_centerClosure_eq_top hspan)

theorem isSimpleRing_of_centerClosure_eq_top {E : Subalgebra F A}
    (hspan : centerClosure E = ⊤) : IsSimpleRing E := by
  let _ : IsSemisimpleRing E := isSemisimpleRing_of_centerClosure_eq_top hspan
  have _ : Nontrivial E := ⟨⟨1, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, fun I hI => ?_⟩
  obtain ⟨e, he, hcomm, hmem⟩ := Parts.central_ideal I
  have hec : e.val ∈ Subalgebra.center F A :=
    mem_center_of_commute hspan fun x hx =>
      congrArg Subtype.val (hcomm ⟨x, hx⟩)
  rcases center_idempotent_eq_zero_or_one (F := F) (congrArg Subtype.val he.eq) hec with h0 | h1
  · left
    apply bot_unique
    intro x hx
    have hxe : x * e = x := (hmem x).mp hx
    have he0 : e = 0 := Subtype.ext h0
    rw [he0, mul_zero] at hxe
    exact hxe.symm
  · right
    have he1 : e = 1 := Subtype.ext h1
    have h1I : (1 : E) ∈ I := (hmem 1).mpr (by rw [he1, mul_one])
    exact (Ideal.eq_top_iff_one I).mpr h1I

theorem eq_of_le_of_center_le {E C : Subalgebra F A} (hEC : E ≤ C)
    (hspan : centerClosure E = ⊤) (hZ : C ⊓ Subalgebra.center F A ≤ E) : E = C := by
  classical
  let _ : Fintype (Subalgebra.center F A) := Fintype.ofFinite _
  let _ : IsSemisimpleRing E := isSemisimpleRing_of_centerClosure_eq_top hspan
  let _ : IsSimpleRing E := isSimpleRing_of_centerClosure_eq_top hspan
  suffices hstep : ∀ (s : Finset (Subalgebra.center F A)),
      ∀ x ∈ C, x ∈ spanOver E s → x ∈ E by
    apply le_antisymm hEC
    intro x hx
    exact hstep Finset.univ x hx
      (centerClosure_le_spanOver_univ E
        ((Subalgebra.mem_toSubmodule (centerClosure E)).mpr (hspan.symm ▸ Algebra.mem_top)))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x _ hx
    have h0 : x = 0 := by simpa [spanOver] using hx
    subst h0
    exact E.zero_mem
  | insert z s _ ih =>
    let W := spanOver E s
    let I : TwoSidedIdeal E := TwoSidedIdeal.mk'
      {e : E | ∃ w ∈ W, z.val * e.val + w ∈ C}
      ⟨0, W.zero_mem, by simp⟩
      (by
        rintro e₁ e₂ ⟨w₁, hw₁, hc₁⟩ ⟨w₂, hw₂, hc₂⟩
        refine ⟨w₁ + w₂, W.add_mem hw₁ hw₂, ?_⟩
        have hsum := C.add_mem hc₁ hc₂
        simpa only [Subalgebra.coe_add, mul_add, add_assoc, add_left_comm] using hsum)
      (by
        rintro e ⟨w, hw, hc⟩
        refine ⟨-w, W.neg_mem hw, ?_⟩
        have hneg := C.neg_mem hc
        simpa only [Subalgebra.coe_neg, mul_neg, neg_add] using hneg)
      (by
        rintro a e ⟨w, hw, hc⟩
        refine ⟨a.val * w, mul_left_mem_spanOver E s a.property hw, ?_⟩
        have hmul := C.mul_mem (hEC a.property) hc
        have hcz : a.val * z.val = z.val * a.val :=
          (Subalgebra.mem_center_iff (R := F)).mp z.property a.val
        have heq : a.val * (z.val * e.val + w) = z.val * (a * e).val + a.val * w := by
          rw [mul_add, ← mul_assoc, hcz, mul_assoc]
          rfl
        rwa [← heq])
      (by
        rintro e a ⟨w, hw, hc⟩
        refine ⟨w * a.val, mul_right_mem_spanOver E s hw a.property, ?_⟩
        have hmul := C.mul_mem hc (hEC a.property)
        have heq : (z.val * e.val + w) * a.val = z.val * (e * a).val + w * a.val := by
          rw [add_mul, mul_assoc]
          rfl
        rwa [← heq])
    intro x hxC hxS
    rw [spanOver, Finset.sup_insert] at hxS
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hxS
    obtain ⟨e, heE, rfl⟩ := hu
    change z.val * e + w ∈ C at hxC
    change z.val * e + w ∈ E
    by_cases he0 : e = 0
    · subst he0
      rw [mul_zero, zero_add] at hxC ⊢
      exact ih w hxC hw
    · have heI : (⟨e, heE⟩ : E) ∈ I := ⟨w, hw, by simpa only [sub_zero] using hxC⟩
      have hene : (⟨e, heE⟩ : E) ≠ 0 := fun h => he0 (congrArg Subtype.val h)
      have h1I : (1 : E) ∈ I := IsSimpleRing.one_mem_of_ne_zero_mem I hene heI
      obtain ⟨w', hw', hyC⟩ := h1I
      have hyC' : z.val + w' ∈ C := by
        simpa only [sub_zero, Subalgebra.coe_one, mul_one] using hyC
      let y : A := z.val + w'
      obtain ⟨d⟩ := Diagonal.exists_witness E A
      let avg : A := ∑ i : d.I, (d.x i).val * y * (d.y i).val
      have havgC : avg ∈ C :=
        Subalgebra.sum_mem C fun i _ =>
          C.mul_mem (C.mul_mem (hEC (d.x i).property) hyC') (hEC (d.y i).property)
      have havgZ : avg ∈ Subalgebra.center F A := by
        apply mem_center_of_commute hspan
        intro a ha
        let f : E →+ E →+ A :=
          AddMonoidHom.mk' (fun u =>
            AddMonoidHom.mk' (fun v => u.val * y * v.val) fun v₁ v₂ => by
              simp only [Subalgebra.coe_add, mul_add])
            fun u₁ u₂ => AddMonoidHom.ext fun v => by
              simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Subalgebra.coe_add,
                add_mul]
        have hbal := d.balance ⟨a, ha⟩ f
        have hlhs : a * avg = ∑ i : d.I, f (⟨a, ha⟩ * d.x i) (d.y i) := by
          dsimp [avg, f]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change a * ((d.x i).val * y * (d.y i).val) = (a * (d.x i).val) * y * (d.y i).val
          simp only [mul_assoc]
        have hrhs : avg * a = ∑ i : d.I, f (d.x i) (d.y i * ⟨a, ha⟩) := by
          dsimp [avg, f]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          change (d.x i).val * y * (d.y i).val * a = (d.x i).val * y * ((d.y i).val * a)
          simp only [mul_assoc]
        exact ((hlhs.trans hbal).trans hrhs.symm).symm
      have havgE : avg ∈ E := hZ ⟨havgC, havgZ⟩
      have hmass : ∑ i : d.I, (d.x i).val * (d.y i).val = (-1 : A) := by
        have hm := congrArg E.val d.mass
        change ∑ i : d.I, E.val (d.x i) * E.val (d.y i) = -1
        simpa only [map_sum, map_mul, map_neg, map_one] using hm
      have hsumW : y + avg ∈ W := by
        have hsplit : avg = -z.val + ∑ i : d.I, (d.x i).val * w' * (d.y i).val := by
          have hterm (i : d.I) :
              (d.x i).val * y * (d.y i).val =
                z.val * ((d.x i).val * (d.y i).val) + (d.x i).val * w' * (d.y i).val := by
            dsimp [y]
            rw [mul_add, add_mul]
            congr 1
            rw [← mul_assoc, (Subalgebra.mem_center_iff (R := F)).mp z.property (d.x i).val,
              mul_assoc]
          dsimp [avg]
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, mul_neg_one]
        have heq : y + avg = w' + ∑ i : d.I, (d.x i).val * w' * (d.y i).val := by
          dsimp [y]
          rw [hsplit]
          abel
        rw [heq]
        refine W.add_mem hw' (Submodule.sum_mem W fun i _ => ?_)
        exact mul_right_mem_spanOver E s
          (mul_left_mem_spanOver E s (d.x i).property hw') (d.y i).property
      have hyE : y ∈ E := by
        have hyavgE : y + avg ∈ E := ih (y + avg) (C.add_mem hyC' havgC) hsumW
        have hsub := E.sub_mem hyavgE havgE
        simpa only [add_sub_cancel_right] using hsub
      have hdiffC : (z.val * e + w) - y * e ∈ C :=
        C.sub_mem hxC (C.mul_mem (hEC hyE) (hEC heE))
      have hdiffW : (z.val * e + w) - y * e ∈ W := by
        have heq : (z.val * e + w) - y * e = w - w' * e := by
          dsimp [y]
          rw [add_mul]
          abel
        rw [heq]
        exact W.sub_mem hw (mul_right_mem_spanOver E s hw' heE)
      have hdiffE : (z.val * e + w) - y * e ∈ E := ih _ hdiffC hdiffW
      have hres := E.add_mem hdiffE (E.mul_mem hyE heE)
      simpa only [sub_add_cancel] using hres

private theorem subfield_pow_card {K : Type*} [Field K] [Algebra F K] [Finite K]
    (S : Subalgebra F K) (x : S) : x ^ Nat.card S = x := by
  let _ : Fintype S := Fintype.ofFinite S
  have _ : IsDomain S := inferInstance
  let _ : Field S := (Finite.isField_of_domain S).toField
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

theorem subfield_eq_of_card_eq {K : Type*} [Field K] [Algebra F K] [Finite K]
    {S₁ S₂ : Subalgebra F K} (hcard : Nat.card S₁ = Nat.card S₂) : S₁ = S₂ := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let q := Nat.card S₁
  have h1lt : 1 < q := by
    have _ : Nontrivial S₁ := ⟨⟨1, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
    exact Finite.one_lt_card
  let p : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hdeg : p.natDegree = q := by
    have hlt : (Polynomial.X : Polynomial K).natDegree <
        (Polynomial.X ^ q : Polynomial K).natDegree := by
      simp [h1lt]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hp0 : p ≠ 0 := by
    intro h
    have h0 : p.natDegree = 0 := by simp [h]
    omega
  have hroots (S : Subalgebra F K) (hS : Nat.card S = q) :
      (Finset.univ.filter (fun x : K => x ∈ S)) = p.roots.toFinset := by
    let _ : Fintype S := Fintype.ofFinite S
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
      simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      have hpow := congrArg Subtype.val (subfield_pow_card S ⟨x, hxS⟩)
      rw [hS] at hpow
      simpa only [Subalgebra.coe_pow] using hpow
    · refine (Multiset.toFinset_card_le p.roots).trans ?_
      refine (Polynomial.card_roots' p).trans ?_
      rw [hdeg, ← hS, Nat.card_eq_fintype_card]
      exact le_of_eq (Fintype.card_subtype (fun x : K => x ∈ S))
  have heq : (Finset.univ.filter (fun x : K => x ∈ S₁)) =
      (Finset.univ.filter (fun x : K => x ∈ S₂)) :=
    (hroots S₁ rfl).trans (hroots S₂ hcard.symm).symm
  ext x
  have hx := Finset.ext_iff.mp heq x
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx

theorem center_inter_eq_of_card_eq {K₁ K₂ : Subalgebra F A}
    (hcard : Nat.card (K₁ ⊓ Subalgebra.center F A : Subalgebra F A) =
      Nat.card (K₂ ⊓ Subalgebra.center F A : Subalgebra F A)) :
    K₁ ⊓ Subalgebra.center F A = K₂ ⊓ Subalgebra.center F A := by
  let _ : Field (Subalgebra.center F A) := centerField (F := F) (A := A)
  let S₁ : Subalgebra F (Subalgebra.center F A) := K₁.comap (Subalgebra.center F A).val
  let S₂ : Subalgebra F (Subalgebra.center F A) := K₂.comap (Subalgebra.center F A).val
  have heqCard (K : Subalgebra F A) :
      Nat.card (K.comap (Subalgebra.center F A).val) =
        Nat.card (K ⊓ Subalgebra.center F A : Subalgebra F A) :=
    Nat.card_congr
      { toFun := fun x => ⟨x.val.val, x.property, x.val.property⟩
        invFun := fun x => ⟨⟨x.val, x.property.2⟩, x.property.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hS : S₁ = S₂ := subfield_eq_of_card_eq
    ((heqCard K₁).trans (hcard.trans (heqCard K₂).symm))
  ext x
  constructor
  · rintro ⟨hx1, hxZ⟩
    have hx2 : ⟨x, hxZ⟩ ∈ S₂ := hS ▸ hx1
    exact ⟨hx2, hxZ⟩
  · rintro ⟨hx2, hxZ⟩
    have hx1 : ⟨x, hxZ⟩ ∈ S₁ := hS.symm ▸ hx2
    exact ⟨hx1, hxZ⟩

theorem centerClosure_inf_ne_top_of_ne {K₁ K₂ : Subalgebra F A}
    (h₁ : centerClosure K₁ = ⊤) (h₂ : centerClosure K₂ = ⊤)
    (hcard : Nat.card (Subalgebra.center F K₁) = Nat.card (Subalgebra.center F K₂))
    (hne : K₁ ≠ K₂) : centerClosure (K₁ ⊓ K₂) ≠ ⊤ := by
  intro hinf
  have hZcard :
      Nat.card (K₁ ⊓ Subalgebra.center F A : Subalgebra F A) =
        Nat.card (K₂ ⊓ Subalgebra.center F A : Subalgebra F A) := by
    rw [← card_center_eq_card_inter h₁, ← card_center_eq_card_inter h₂, hcard]
  have hZeq := center_inter_eq_of_card_eq hZcard
  have h1 : K₁ ⊓ K₂ = K₁ := by
    apply eq_of_le_of_center_le inf_le_left hinf
    intro z hz
    have hz2 : z ∈ K₂ ⊓ Subalgebra.center F A := hZeq ▸ hz
    exact ⟨hz.1, hz2.1⟩
  have h2 : K₁ ⊓ K₂ = K₂ := by
    apply eq_of_le_of_center_le inf_le_right hinf
    intro z hz
    have hz1 : z ∈ K₁ ⊓ Subalgebra.center F A := hZeq.symm ▸ hz
    exact ⟨hz1.1, hz.1⟩
  exact hne (h1.symm.trans h2)

theorem centerClosure_inf_ne_top_of_equiv {K₁ K₂ : Subalgebra F A}
    (h₁ : centerClosure K₁ = ⊤) (h₂ : centerClosure K₂ = ⊤)
    (e : K₁ ≃ₐ[F] K₂) (hne : K₁ ≠ K₂) : centerClosure (K₁ ⊓ K₂) ≠ ⊤ := by
  refine centerClosure_inf_ne_top_of_ne h₁ h₂ ?_ hne
  exact Nat.card_congr
    { toFun := fun x => ⟨e x.val, (mem_center_map_iff e x.val).mpr x.property⟩
      invFun := fun y => ⟨e.symm y.val, (mem_center_map_iff e.symm y.val).mpr y.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }

end Simple

end GI.Auxiliary.SingleExponential.Components.Subfields
