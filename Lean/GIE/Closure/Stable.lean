module

public import GIE.Closure.Refine

@[expose] public section

/-! # Least stable refinement, monotonicity and closed seed sets -/

noncomputable section
namespace GIE.Closure

open Equiv

variable {V W C D : Type}

variable {c : V → C} {L : V → V → D} {A B : V → Prop}
  {P : Relation V} {t u : ℕ}

def final (c : V → C) (L : V → V → D) (t : ℕ) (A : V → Prop) : Relation V :=
  rounds (step L t) (start c A) (Nat.card (V × V))

def cl (c : V → C) (L : V → V → D) (t : ℕ) (A : V → Prop) : V → Prop :=
  point (final c L t A)

theorem valid (c : V → C) (L : V → V → D) (t : ℕ) (A : V → Prop) (i : ℕ) :
    Equivalence (rounds (step L t) (start c A) i) := by
  induction i with
  | zero => exact start_equiv c A
  | succ i ih => exact split_equiv t (refine_equiv L ih)

theorem valid_final (c : V → C) (L : V → V → D) (t : ℕ) (A : V → Prop) :
    Equivalence (final c L t A) := valid c L t A _

theorem below (c : V → C) (L : V → V → D) (t : ℕ) (A : V → Prop) (i : ℕ) :
    rounds (step L t) (start c A) i ≤ start c A := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact le_trans (step_le _ _ _) ih

theorem seed : A ≤ cl c L t A := by
  intro x hx y hy
  exact (below _ _ _ _ _ _ _ hy).2.resolve_right (fun h => h.1 hx)

theorem initial_iff (he : Equivalence P) :
    P ≤ start c A ↔ (∀ x y, P x y → c x = c y) ∧ A ≤ point P := by
  constructor
  · exact fun h => ⟨fun _ _ e => (h _ _ e).1,
      fun _ a _ e => (h _ _ e).2.resolve_right (fun k => k.1 a)⟩
  · rintro ⟨h,k⟩ x y e
    refine ⟨h x y e,or_iff_not_imp_left.mpr fun ne => ?_⟩
    exact ⟨fun a => ne (k x a y e),fun a => ne (k y a x (he.symm e)).symm⟩

variable [Finite V]

theorem stable : step L t (final c L t A) = final c L t A :=
  fixed (step_le L t) _ le_rfl

omit [Finite V] in
theorem factors (hs : step L t P = P) : refine L P = P ∧ split t P = P := by
  have e : refine L P = P := le_antisymm (fun _ _ h => h.1)
    (fun _ _ h => (show step L t P _ _ from hs.symm ▸ h).1)
  exact ⟨e,by unfold step at hs; rwa [e] at hs⟩

theorem small {x : V} (h : amount (final c L t A x) ≤ t) : cl c L t A x := by
  intro y e
  have p : split t (final c L t A) x y := (factors (stable (L := L))).2.symm ▸ e
  exact p.2.resolve_right (not_lt.mpr h)

theorem all_points (h : Nat.card V ≤ t) (x : V) : cl c L t A x :=
  small ((Finite.card_subtype_le _).trans h)

theorem least (h : P ≤ start c A) (hs : step L t P = P) (hu : u ≤ t) :
    P ≤ final c L u A := by
  have k : ∀ i, P ≤ rounds (step L u) (start c A) i := by
    intro i
    induction i with
    | zero => exact h
    | succ i ih =>
      exact le_trans (le_of_eq hs.symm) (split_mono hu (refine_mono L ih))
  exact k _

theorem mono (h : A ≤ B) (hu : u ≤ t) : final c L t B ≤ final c L u A := by
  refine least (le_trans (below c L t B _) ?_) stable hu
  rintro x y ⟨a,b⟩
  exact ⟨a,b.imp_right (fun z => ⟨mt (h x) z.1,mt (h y) z.2⟩)⟩

theorem cl_mono (h : A ≤ B) (hu : u ≤ t) : cl c L u A ≤ cl c L t B :=
  fun _ hx y e => hx y (mono h hu _ _ e)

theorem closed (h : A ≤ B) (k : B ≤ cl c L t A) : final c L t B = final c L t A :=
  le_antisymm (mono h le_rfl) (least ((initial_iff (valid_final _ _ _ _)).mpr
    ⟨fun _ _ e => (below _ _ _ _ _ _ _ e).1,k⟩) stable le_rfl)

theorem idempotent : cl c L t (cl c L t A) = cl c L t A :=
  congrArg point (closed seed le_rfl)

end GIE.Closure
