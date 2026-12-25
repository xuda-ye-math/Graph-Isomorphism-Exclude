module

public import GIE.Closure.Graphs
public import Mathlib.GroupTheory.Perm.Support

@[expose] public section

/-! # Deleting disjoint padding from a refinement calculation -/

noncomputable section
namespace GIE.Closure

open Equiv
open scoped Classical

variable {V C D E F : Type} {U : V → Prop} {P : Relation V} {Q : Relation (Subtype U)}
  {L : V → V → D} {M : Subtype U → Subtype U → F}

structure Padding (U : V → Prop) (L : V → V → D) (M : Subtype U → Subtype U → F) : Prop where
  inside : ∀ x y z w : Subtype U, L x z = L y w ↔ M x z = M y w
  outside : ∀ x y : Subtype U, ∀ z, ¬U z → L x z = L y z

theorem Padding.trim (a : Padding U L M) (e : Equivalence P)
    (s : ∀ x y, P x y → (U x ↔ U y))
    (r : ∀ x y : Subtype U, P x y ↔ Q x y)
    (x y : Subtype U) : refine L P x y ↔ refine M Q x y := by
  refine and_congr (r x y) ⟨?_,?_⟩
  · rintro ⟨g,h⟩
    let k := g.subtypeEquiv (p := U) (q := U) (fun z => s _ _ (h z).1)
    exact ⟨k,fun z => ⟨(r z (k z)).mp (h z).1,(a.inside x y z (k z)).mp (h z).2⟩⟩
  · rintro ⟨g,h⟩
    refine ⟨Perm.ofSubtype g,fun z => ?_⟩
    by_cases hz : U z
    · let w : Subtype U := ⟨z,hz⟩
      rw [Perm.ofSubtype_apply_coe g w]
      exact ⟨(r w (g w)).mpr (h w).1,(a.inside x y w (g w)).mpr (h w).2⟩
    · rw [Perm.ofSubtype_apply_of_not_mem g hz]
      exact ⟨e.refl z,a.outside x y z hz⟩

theorem trimmed_amount (s : ∀ x y, P x y → (U x ↔ U y))
    (r : ∀ x y : Subtype U, P x y ↔ Q x y) (x : Subtype U) :
    amount (P x) = amount (Q x) := by
  let g (z : Subtype (P x)) : Subtype U := ⟨z.val,(s _ _ z.property).mp x.property⟩
  exact Nat.card_congr (show Subtype (P x) ≃ Subtype (Q x) from
    ⟨fun z => ⟨g z,(r x _).mp z.property⟩,
     fun z => ⟨z.val.val,(r x _).mpr z.property⟩,fun _ => rfl,fun _ => rfl⟩)

variable [Finite V] {c : V → C} {d : Subtype U → E} {A : V → Prop} {B : Subtype U → Prop}

theorem Padding.closure (a : Padding U L M)
    (s : ∀ x y, c x = c y → (U x ↔ U y))
    (r : ∀ x y : Subtype U, start c A x y ↔ start d B x y)
    (t : ℕ) (x : Subtype U) : cl c L t A x ↔ cl d M t B x := by
  let R := rounds (step L t) (start c A)
  let S := rounds (step M t) (start d B)
  have sep (i : ℕ) (u v : V) (h : R i u v) : U u ↔ U v :=
    s _ _ (below _ _ _ _ _ _ _ h).1
  have rel (i : ℕ) (u v : Subtype U) : R i u v ↔ S i u v := by
    induction i generalizing u v with
    | zero => exact r u v
    | succ i ih =>
      have p := a.trim (valid c L t A i) (sep i) ih
      have b := trimmed_amount (P := refine L (R i)) (fun z w h => sep i z w h.1) p u
      exact and_congr (p u v) (or_congr Subtype.val_inj (by rw [b]))
  have f (u v : Subtype U) : final c L t A u v ↔ final d M t B u v := by
    let k := Nat.card (V × V) + Nat.card (Subtype U × Subtype U)
    have h : R k = final c L t A := unchanged stable (Nat.le_add_right ..)
    have g : S k = final d M t B := unchanged stable (Nat.le_add_left ..)
    rw [← h,← g]
    exact rel k u v
  exact ⟨fun h y e => Subtype.ext (h y ((f x y).mpr e)),fun h y e =>
    congrArg Subtype.val (h ⟨y,(sep _ _ _ e).mp x.property⟩ ((f x _).mp e))⟩

end GIE.Closure
