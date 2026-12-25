module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Scalar

@[expose] public section

/-!
# A bounded saturation using coset representatives

Starting from a space stable under the derived subgroup, the span of
the inverse translates by a transversal gives an invariant space. The
transversal is used only for the computation and the rank estimate.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module SmallRoot

section Translates

variable {F H E : Type} [Field F] [Group H] [Ring E] [Algebra F E]
    (a : H →* E ≃ₐ[F] E) (V : Submodule F E)

def total : Submodule F E := ⨆ g, V.map (a g).toLinearMap

theorem total_mem (g : H) {t : E} (ht : t ∈ V) : a g t ∈ total a V :=
  Submodule.mem_iSup_of_mem g ⟨t, ht, rfl⟩

theorem le_total : V ≤ total a V := by
  intro t ht
  simpa using total_mem a V 1 ht

theorem total_invariant (g : H) (t : E) (ht : t ∈ total a V) : a g t ∈ total a V := by
  refine Submodule.iSup_induction _ (motive := fun x => a g x ∈ total a V) ht ?_ ?_ ?_
  · rintro h _ ⟨u, hu, rfl⟩
    exact (show a (g*h) u = a g (a h u) by rw [map_mul]; rfl) ▸ total_mem a V (g*h) hu
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem total_invariant_iff (g : H) (t : E) : t ∈ total a V ↔ a g t ∈ total a V := by
  refine ⟨total_invariant a V g t, fun h => ?_⟩
  have hh := total_invariant a V g⁻¹ _ h
  rwa [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at hh

/-- Inverse translates are used because the representatives occur on
the right in the decomposition of a label. -/
def translates : List H → Submodule F E
  | [] => ⊥
  | g :: l => V.map (a g⁻¹).toLinearMap ⊔ translates l

theorem translates_le (l : List H) : translates a V l ≤ total a V := by
  induction l with
  | nil => exact bot_le
  | cons g l ih => exact sup_le (le_iSup (fun h => V.map (a h).toLinearMap) g⁻¹) ih

theorem part_le {g : H} (l : List H) (hg : g ∈ l) :
    V.map (a g⁻¹).toLinearMap ≤ translates a V l := by
  induction l with
  | nil => cases hg
  | cons h l ih =>
    rcases List.mem_cons.mp hg with rfl | he
    · exact le_sup_left
    · exact (ih he).trans le_sup_right

theorem translates_eq (l : List H) (cover : ∀ g, ∃ r ∈ l, g * r⁻¹ ∈ commutator H)
    (inv : ∀ g ∈ commutator H, ∀ t ∈ V, a g t ∈ V) :
    translates a V l = total a V := by
  refine le_antisymm (translates_le a V l) (iSup_le fun g => ?_)
  obtain ⟨r, hr, h⟩ := cover g⁻¹
  have hg : r * g ∈ commutator H := by simpa using (commutator H).inv_mem h
  rintro _ ⟨t, ht, rfl⟩
  refine part_le a V l hr ⟨a (r*g) t, inv _ hg _ ht, ?_⟩
  change a r⁻¹ (a (r*g) t) = a g t
  rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel_left]

theorem translates_rank [Finite E] (l : List H) :
    finrank F (translates a V l) ≤ l.length * finrank F V := by
  induction l with
  | nil => rw [translates, Module.finrank_zero_of_subsingleton]; exact Nat.zero_le _
  | cons g l ih =>
    let U := V.map (a g⁻¹).toLinearMap
    have e : finrank F U = finrank F V := (a g⁻¹).toLinearEquiv.finrank_map_eq V
    rw [translates, List.length_cons, Nat.add_mul, one_mul]
    have h := Submodule.finrank_sup_add_finrank_inf_eq U (translates a V l)
    change finrank F (U ⊔ translates a V l : Submodule F E) ≤ _
    omega

end Translates

section Local

variable {F G I Z : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) (z : Z) [∀ i, IsSimpleRing (C i)] [∀ i, Finite (C i)]

def tests (x : operators (D.K z)) : Submodule F (operators (D.K z)) :=
  (Escape.test (derivedAction D z) x).restrictScalars F

theorem tests_closed (x : operators (D.K z)) (g : σ.stabilizer z)
    (hg : g ∈ commutator (σ.stabilizer z)) :
    ∀ t ∈ tests D z x, stabilizerAction D z g t ∈ tests D z x :=
  Escape.invariant (derivedAction D z) x ⟨g, hg⟩

/-- Center scalars preserve every translate, since the ambient pullback
acts by an automorphism on the center. -/
theorem total_scalar (x : operators (D.K z)) (r : Subalgebra.center F (C (c z)))
    {t : operators (D.K z)} (ht : t ∈ total (stabilizerAction D z) (tests D z x)) :
    r • t ∈ total (stabilizerAction D z) (tests D z x) := by
  let J := total (stabilizerAction D z) (tests D z x)
  refine Submodule.iSup_induction _ (motive := fun u => r • u ∈ J) ht ?_ ?_ ?_
  · rintro g _ ⟨u, hu, rfl⟩
    let e := carry D ((σ.mem_stabilizer z g.val).mp g.property)
    let b : Subalgebra.center F (C (c z)) :=
      ⟨e.symm r.val, (mem_center_map_iff e.symm r.val).mpr r.property⟩
    have hb : b • u ∈ tests D z x := (Escape.test (derivedAction D z) x).smul_mem b hu
    have he : stabilizerAction D z g (b • u) = r • stabilizerAction D z g u := by
      apply Subtype.ext
      change e (e.symm r.val * u.val) = r.val * e u.val
      rw [map_mul, AlgEquiv.apply_symm_apply]
    exact he ▸ total_mem (stabilizerAction D z) (tests D z x) g hb
  · rw [smul_zero]
    exact J.zero_mem
  · intro u v hu hv
    rw [smul_add]
    exact J.add_mem hu hv

end Local

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
