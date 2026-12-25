module

public import GITheory.Abelian.Types.Table

@[expose] public section

/-!
# Projecting the principal table

The top may be a concrete permutation image. The chosen lifts need not
form a homomorphism. All labels survive the projection, including labels
whose coordinate image is trivial.
-/

namespace GI.Abelian.Types

structure Projection {G : Type*} [Group G] (H : Subgroup G) (Q : Type*) [Group Q] where
  π : G →* Q
  kernel : π.ker = H
  lift : Q → G
  right_inv : Function.RightInverse lift π

end GI.Abelian.Types

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

omit [H.Normal] in
theorem maps_one (g : G) : p.π g = 1 ↔ g ∈ H := by
  rw [← MonoidHom.mem_ker,p.kernel]

theorem factor (a : Index ρ H) (g k : G) (he : p.π g = p.π k) :
    (action ρ H).act a g = (action ρ H).act a k := by
  have hh : g*k⁻¹ ∈ H := (p.maps_one _).mp (by rw [map_mul,map_inv,he,mul_inv_cancel])
  have h := congrArg (fun b => (action ρ H).act b k) (fixes a hh)
  rwa [← RightAction.act_mul,inv_mul_cancel_right] at h

def labels : RightAction Q (Index ρ H) where
  act a q := (action ρ H).act a (p.lift q)
  act_one a := fixes a ((p.maps_one _).mp (p.right_inv _))
  act_mul a q r := by
    rw [← RightAction.act_mul]
    exact p.factor ρ a _ _ (by rw [map_mul,p.right_inv,p.right_inv,p.right_inv])

theorem labels_apply (a : Index ρ H) (g : G) :
    (p.labels ρ).act a (p.π g) = (action ρ H).act a g :=
  p.factor ρ a _ _ (p.right_inv _)

theorem onto (hs : ρ.Simple) : (p.labels ρ).Transitive := by
  intro a b
  obtain ⟨g,hg⟩ := transitive H hs a b
  exact ⟨_,(p.labels_apply ρ a g).trans hg⟩

def projected (x y : V) : Table Q (Index ρ H) := fun a b => p.π '' table ρ H x y a b

theorem compatible_top (x y : V) :
    Compatible (p.labels ρ) (p.projected ρ x y) where
  moves := by
    rintro a b _ ⟨g,hg,rfl⟩
    exact (p.labels_apply ρ a g).trans hg.1
  ternary := by
    rintro a a' b b' _ _ _ ⟨g,hg,rfl⟩ ⟨k,hk,rfl⟩ ⟨l,hl,rfl⟩
    exact ⟨_,(compatible ρ H x y).ternary hg hk hl,by rw [map_mul,map_mul,map_inv]⟩

theorem matches_iff (x y : V) (q : Q) :
    q ∈ Matches (p.labels ρ) (p.projected ρ x y) ↔
      ∀ a : Index ρ H, ∃ g, p.π g = q ∧
        ρ.act g (column a x).val = (column ((p.labels ρ).act a q) y).val := by
  constructor
  · intro h a
    obtain ⟨g,hg,he⟩ := h a
    exact ⟨g,he,hg.2⟩
  · intro h a
    obtain ⟨g,hg,he⟩ := h a
    exact ⟨g,⟨by rw [← hg,p.labels_apply],he⟩,hg⟩

end GI.Abelian.Types.Projection
