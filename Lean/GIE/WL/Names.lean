module

public import GIE.WL.Relabel
public import GIE.Saturation.Rank

@[expose] public section

/-! # Consecutive names, old colors and strict growth on a split -/

noncomputable section
namespace GIE.WL

open GIE.Saturation (index rank_lt)
open GIE.Closure Set

variable {I β γ : Type} {f : I → β} {g : I → γ}

private def forget (f : I → β) (g : I → γ) (v : range g) : range f :=
  rangeFactorization f (rangeSplitting g v)

private theorem project (h : ∀ a b, g a = g b → f a = f b) (x : I) :
    forget f g (rangeFactorization g x) = rangeFactorization f x :=
  Subtype.ext (h _ _ (apply_rangeSplitting g _))

private theorem onto (h : ∀ a b, g a = g b → f a = f b) :
    Function.Surjective (forget f g) := by
  intro v
  obtain ⟨x,rfl⟩ := rangeFactorization_surjective v
  exact ⟨_,project h x⟩

variable [Finite I]

theorem growth (h : ∀ a b, g a = g b → f a = f b)
    (u : ¬ ∀ a b, f a = f b → g a = g b) :
    Nat.card (range f) < Nat.card (range g) := by
  have ne : ¬Function.Injective (forget f g) := by
    intro e
    apply u
    intro x y q
    apply congrArg Subtype.val (show rangeFactorization g x = rangeFactorization g y from
      e (by rw [project h,project h]; exact Subtype.ext q))
  let := Fintype.ofFinite (range f)
  let := Fintype.ofFinite (range g)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective _ (onto h) ne

variable [LinearOrder β] [LinearOrder γ]

/-- The count is over distinct occurring signatures, starting at zero. -/
def dense (f : I → β) (x : I) :=
  index (fun v : range f => v.val) (rangeFactorization f x)

theorem dense_lt {x y : I} : dense f x < dense f y ↔ f x < f y := rank_lt

omit [Finite I] in
theorem dense_congr (q : ∀ x y, f x < f y ↔ g x < g y) : dense f = dense g := by
  have h (x y) : g x = g y → f x = f y := (tied (q x y) (q y x)).mpr
  have k (x y) : f x = f y → g x = g y := (tied (q x y) (q y x)).mp
  let e : range f ≃ range g :=
    ⟨forget g f,forget f g,
     fun v => by obtain ⟨x,rfl⟩ := rangeFactorization_surjective v; rw [project k,project h],
     fun v => by obtain ⟨x,rfl⟩ := rangeFactorization_surjective v; rw [project h,project k]⟩
  funext x
  unfold dense index
  apply through e
  intro v
  obtain ⟨y,rfl⟩ := rangeFactorization_surjective v
  change f y < f x ↔ (forget g f (rangeFactorization f y)).val < g x
  rw [project k]
  exact q y x

end GIE.WL
