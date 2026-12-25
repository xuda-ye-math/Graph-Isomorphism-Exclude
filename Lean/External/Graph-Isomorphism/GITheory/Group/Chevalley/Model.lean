module

public import GITheory.Group.Chevalley.Fixed

@[expose] public section

/-!
# A matrix criterion for the families with an adjoint realization

Only one long-root chart is required. The remainder of the covering
group is unrestricted, and the order of the group need not be known.
The extension degree and the square of the dimension enter only
through their product.
-/

namespace GI.Chevalley

open Module
universe u v
variable {F E Z W : Type v} [Field F] [Field E] [AddCommGroup Z] [Module E Z]
  [AddCommGroup W] [Module E W] {T : Type u} [Group T]

abbrev Ambient (E Z W : Type*) [Field E] [AddCommGroup Z] [Module E Z]
    [AddCommGroup W] [Module E W] :=
  Space E Z W ≃ₗ[E] Space E Z W

/-- The test uses only membership of the two one-parameter families,
the action of the twist on one subgroup, and a central quotient. -/
def Realization (ℓ : Z →ₗ[E] E) (W : Type v) [AddCommGroup W] [Module E W]
    (ι : F →+* E) (T : Type u) [Group T] : Prop :=
  ∃ (A : Subgroup (Ambient E Z W)) (B : Subgroup A) (σ : A ≃* A),
    (∀ a, upper ℓ W (ι a) ∈ B.map A.subtype) ∧
    (∀ a, lower ℓ W (ι a) ∈ B.map A.subtype) ∧ Diagram σ B ∧
    ∃ p : fixed σ →* T, Function.Surjective p ∧ p.ker ≤ Subgroup.center (fixed σ)

variable [Finite F] [Finite E] [Finite W] [Finite Z]
  {ℓ : Z →ₗ[E] E} {ι : F →+* E} {e n : ℕ}

theorem Realization.bounded (h : Realization ℓ W ι T)
    (he : Nat.card E ≤ Nat.card F ^ e) (hn : finrank E (Space E Z W) ≤ n) :
    Simple.BoundedRoot.{u,v} T (e * n^2) := by
  obtain ⟨A,B,σ,hx,hy,hd,p,hp,hk⟩ := h
  apply Simple.BoundedRoot.of_field
    (fixed_power ℓ ι (MonoidHom.id _) Function.injective_id hx hy hd p hk)
  exact order_of_cover (A.subtype.comp (fixed σ).subtype)
    (A.subtype_injective.comp (fixed σ).subtype_injective) p hp hn he

omit [Finite F] [Finite E] [Finite W] [Finite Z] in
/-- A split group can use the identity twist. -/
theorem split {A : Subgroup (Ambient E Z W)}
    (hx : ∀ a, upper ℓ W (ι a) ∈ A) (hy : ∀ a, lower ℓ W (ι a) ∈ A)
    (p : A →* T) (hp : Function.Surjective p) (hk : p.ker ≤ Subgroup.center A) :
    Realization ℓ W ι T := by
  let σ := MulEquiv.refl A
  refine ⟨A,⊤,σ,?_,?_,Or.inl (fun _ _ => rfl),p.comp (fixed σ).subtype,?_,?_⟩
  · exact fun a => ⟨⟨_,hx a⟩,Subgroup.mem_top _,rfl⟩
  · exact fun a => ⟨⟨_,hy a⟩,Subgroup.mem_top _,rfl⟩
  · intro t
    obtain ⟨a,ha⟩ := hp t
    exact ⟨⟨a,rfl⟩,ha⟩
  · intro a ha
    exact Subgroup.mem_center_iff.mpr fun b =>
      Subtype.ext (Subgroup.mem_center_iff.mp (hk (show a.val ∈ p.ker from ha)) b.val)

omit [Finite E] in
theorem dimension : finrank E (Space E Z W) = 3 + finrank E Z + 2 * finrank E W := by
  let _ := Module.Finite.of_finite (R := E) (M := Z)
  let _ := Module.Finite.of_finite (R := E) (M := W)
  simp only [Space,Module.finrank_prod,Module.finrank_self]
  omega

end GI.Chevalley

namespace GI.Simple

open Chevalley
universe u v

/-- The covering group and the diagram twist are part of the
realization. For split types the identity twist suffices. -/
def AdjointMatrix (T : Type u) [Group T] (b : ℕ) : Prop :=
  ∃ (F E Z W : Type v) (_ : Field F) (_ : Field E) (_ : AddCommGroup Z) (_ : Module E Z)
    (_ : AddCommGroup W) (_ : Module E W) (_ : Finite F) (_ : Finite E)
    (_ : Finite Z) (_ : Finite W) (ℓ : Z →ₗ[E] E) (ι : F →+* E) (e : ℕ),
    Nat.card E ≤ Nat.card F ^ e ∧
    e * (3 + Module.finrank E Z + 2 * Module.finrank E W)^2 ≤ b ∧
    Realization ℓ W ι T

theorem AdjointMatrix.bounded {T : Type u} [Group T] {b : ℕ} (h : AdjointMatrix.{u,v} T b) :
    BoundedRoot.{u,v} T b := by
  obtain ⟨F,E,Z,W,_,_,_,_,_,_,_,_,_,_,ℓ,ι,e,he,hn,h⟩ := h
  exact (h.bounded he (le_of_eq dimension)).mono hn

end GI.Simple
