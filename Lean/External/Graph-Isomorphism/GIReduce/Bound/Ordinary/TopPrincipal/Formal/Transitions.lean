module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Image

@[expose] public section

/-!
# Transporting transitions to a common representative

Each type may use a different group of automorphisms. After changing
the identification at every slot, each transition lies in the chosen
representative stabilizer. Applying a local homomorphism, including the
map recording letters and sign, preserves the transition law.
-/

namespace GI.Vector.Coordinates

open Equiv

variable {H S τ : Type} [Group H]

structure Transitions (H : Type) [Group H] (kind : S → τ)
    (A : τ → Type) [∀ j, Group (A j)] where
  π : H →* Perm S
  preserves : ∀ g x, kind (π g x) = kind x
  step : ∀ j, H → ∀ x, kind x = j → A j
  mul : ∀ j g h x (hx : kind x = j),
    step j (g*h) x hx = step j g (π h x) ((preserves h x).trans hx) * step j h x hx

namespace Transitions

variable {kind : S → τ} {A : τ → Type} [∀ j, Group (A j)]
    (D : Transitions H kind A) (r : ∀ j, ∀ x, kind x = j → A j)

def identify : Transitions H kind A where
  π := D.π
  preserves := D.preserves
  step j g x hx := r j (D.π g x) ((D.preserves g x).trans hx) *
    D.step j g x hx * (r j x hx)⁻¹
  mul j g h x hx := by
    have he : r j (D.π (g*h) x) ((D.preserves (g*h) x).trans hx) =
        r j (D.π g (D.π h x)) ((D.preserves g _).trans ((D.preserves h x).trans hx)) := by
      generalize_proofs h₁ h₂
      have e : (⟨_,h₁⟩ : {y // kind y = j}) = ⟨_,h₂⟩ :=
        Subtype.ext (show D.π (g*h) x = D.π g (D.π h x) by rw [map_mul,Perm.mul_apply])
      exact congrArg (fun y : {y // kind y = j} => r j y.val y.property) e
    rw [he,D.mul]
    group

def constrain (J : ∀ j, Subgroup (A j))
    (inside : ∀ j g x hx, D.step j g x hx ∈ J j) :
    Transitions H kind (fun j => J j) where
  π := D.π
  preserves := D.preserves
  step j g x hx := ⟨D.step j g x hx,inside _ _ _ _⟩
  mul j g h x hx := Subtype.ext (D.mul j g h x hx)

def map {C : τ → Type} [∀ j, Group (C j)] (q : ∀ j, A j →* C j) :
    Transitions H kind C where
  π := D.π
  preserves := D.preserves
  step j g x hx := q j (D.step j g x hx)
  mul j g h x hx := by rw [D.mul,map_mul]

def restrict {K : Type} [Group K] (f : K →* H) : Transitions K kind A where
  π := D.π.comp f
  preserves g x := D.preserves (f g) x
  step j g := D.step j (f g)
  mul j g h x hx := by rw [map_mul]; exact D.mul j _ _ _ hx

variable {G β : Type} [Group G] {B : β → Type} [∀ b, Fintype (B b)] (L : Table G S τ B)
    (T : Transitions H L.kind A) (q : ∀ j, A j →* L.groups j)

def value (g : H) (x : S) : G := (q (L.kind x) (T.step _ g x rfl)).val

theorem value_at (g : H) (x : S) {j : τ} (hx : L.kind x = j) :
    value L T q g x = (q j (T.step j g x hx)).val := by
  subst j
  rfl

def shift : L.Shift H where
  π := T.π
  preserves := T.preserves
  step := value L T q
  mem _ _ := Subtype.property _
  mul g h x := by
    rw [value_at L T q g _ (T.preserves h x)]
    unfold value
    rw [T.mul,map_mul,Subgroup.coe_mul]

end Transitions
end GI.Vector.Coordinates
