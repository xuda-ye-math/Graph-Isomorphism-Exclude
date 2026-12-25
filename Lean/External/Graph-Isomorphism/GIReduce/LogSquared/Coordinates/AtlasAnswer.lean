module

public import GIReduce.LogSquared.Coordinates.AtlasNode

@[expose] public section

/-!
# Interpreting a scalar answer in the original acting group
-/

namespace GI.LogSquared.Coordinates


noncomputable section
open GI.Position.Batches.Mixed GI.Vector.Coordinates Equiv
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    (A : Layout G X ι) (w : ι → ℕ) (u p : ℕ)

open GI.FiniteAlgebra Module
variable [DecidableEq X]

namespace LineModel
variable {A} {F V : Type} [Field F] [AddCommGroup V] [Module F V] (M : LineModel A F V)
def test (v z : V) (g : A.ambient) := ∃ c : Fˣ, (c : F) • M.model.act g v = z

theorem rescale {v z y : V} {g : A.ambient}
    (he : ∃ c : Fˣ, M.model.act g v = (c : F) • y) :
    M.test v z g ↔ ∃ c : Fˣ, (c : F) • y = z := by
  obtain ⟨c,hc⟩ := he
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a*c,by rw [Units.val_mul,mul_smul,← hc,ha]⟩
  rintro ⟨a,ha⟩
  exact ⟨a*c⁻¹,by rw [hc,← mul_smul,← Units.val_mul,inv_mul_cancel_right,ha]⟩

end LineModel

namespace Atlas
variable {A w u p} (D : Atlas A w u p)

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V)

variable [DecidableEq G] [Fintype ι] {r n : ℕ}
    (h : LinearLayout A w u r p) (s : List A.ambient)
    (e : Basis (Fin n) F V) (v z : V)

variable {b : ℕ}

def interpret (ans : Dispatch.Result (D.node M h s e v z).solutions 0 b) :
    Dispatch.Result (hits (D.raised s) (M.test v z ∘ D.projection)) 0 b where
  answer := Dispatch.Result.shift (D.subgroup s).subtype 1 ans.answer
  correct := by
    erw [Dispatch.Result.shift_exact,ans.correct]
    ext g
    constructor
    · rintro ⟨a,ha,rfl⟩
      change a.val * 1 ∈ hits (D.raised s) (M.test v z ∘ D.projection)
      rw [mul_one]
      exact ⟨a.property,ha⟩
    rintro ⟨ha,he⟩
    exact ⟨⟨g,ha⟩,he,mul_one _⟩
  work := ans.work
  bound := ans.bound

variable {H : Type} [Group H] {m : ℕ} (π : H →* Perm (Fin m))
    (hπ : Function.Injective π) (f : H →* A.ambient) (t : List H)
    (ht : listGroup t = ⊤) (ρ : LinearRight F H V)
    (factor : ∀ g : H, ∃ c : Fˣ, ∀ y, M.model.act (f g) y = (c : F) • ρ.act g y)

def line (ans : Dispatch.Result (D.node M h (t.map f) e v z).solutions 0 b) :
    Dispatch.Result {g | ∃ c : Fˣ, (c : F) • ρ.act g v = z} 0 b := by
  refine (D.compare π hπ f t ht (M.test v z) (D.interpret M h _ e v z ans)).replace ?_
  ext g
  obtain ⟨a,ha⟩ := factor g
  exact M.rescale ⟨a,ha v⟩

end Atlas
end
end GI.LogSquared.Coordinates

