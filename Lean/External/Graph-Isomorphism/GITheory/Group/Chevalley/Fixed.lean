module

public import GITheory.Group.Chevalley.Diagonal

@[expose] public section

/-!
# Roots in a diagram and field fixed subgroup

A twist can fix the rank-one subgroup pointwise, or exchange it
with a commuting copy. In the second case the root survives on
the diagonal, including over fields of two and three elements.
-/

namespace GI.Chevalley

variable {F G T : Type*} [Field F] [Group G] [Group T]

def fixed (σ : G ≃* G) : Subgroup G :=
  σ.toMonoidHom.eqLocus (MonoidHom.id _)

theorem fixed_iff (σ : G ≃* G) (a : G) : a ∈ fixed σ ↔ σ a = a := Iff.rfl

/-- Conditions on just one rank-one subgroup. There is no
restriction on the action of the twist away from its orbit. -/
def Diagram (σ : G ≃* G) (B : Subgroup G) : Prop :=
  (∀ a ∈ B, σ a = a) ∨
    ((∀ a ∈ B, σ (σ a) = a) ∧ (∀ a ∈ B, ∀ b ∈ B, Commute a (σ b)))

theorem fixed_product {σ : G ≃* G} {a : G} (h : σ (σ a) = a)
    (hc : Commute a (σ a)) : a * σ a ∈ fixed σ := by
  rw [fixed_iff,map_mul,h,hc.eq]

theorem Witness.power {r : Root F G} {y : G} (h : Witness r y)
    {B : Subgroup G} (hx : ∀ a, r.x a ∈ B) (hh : ∀ c, r.h c ∈ B) (hy : y ∈ B)
    {σ : G ≃* G} (hσ : Diagram σ B) (p : fixed σ →* T)
    (hk : p.ker ≤ Subgroup.center (fixed σ)) : PowerScalars T F 2 := by
  rcases hσ with hs | ⟨hs,hc⟩
  · have hf : B ≤ fixed σ := fun g hg => hs g hg
    let u := r.subgroup (K := fixed σ) (fun a => hf (hx a)) (fun c => hf (hh c))
    apply u.quotient_of_opposed ⟨y,hf hy⟩ _ p hk
    intro a ha he
    exact h.opposed a ha (congrArg Subtype.val he.eq)
  · have hf (g : G) (hg : g ∈ B) : g * σ g ∈ fixed σ :=
      fixed_product (hs g hg) (hc g hg g hg)
    let s := r.map σ.toMonoidHom σ.injective
    let d := r.diagonal s (fun a b => hc _ (hx a) _ (hx b))
      (fun c a => hc _ (hh c) _ (hx a)) (fun a c => hc _ (hx a) _ (hh c))
      y h.opposed (fun a => (hc _ hy _ (hx a)).symm)
    let u := d.subgroup (K := fixed σ) (fun a => hf _ (hx a)) (fun c => hf _ (hh c))
    apply u.quotient_of_opposed ⟨_,hf _ hy⟩ _ p hk
    intro a ha he
    exact h.diagonal (fun b => σ (r.x b)) (σ y)
      (fun i j => hc _ (hx i) _ (hx j)) (fun i => hc _ (hx i) _ hy)
      (fun j => (hc _ hy _ (hx j)).symm) a ha (congrArg Subtype.val he.eq)

variable {E Z W : Type*} [Field E] [AddCommGroup Z] [Module E Z] [AddCommGroup W] [Module E W]
  (ℓ : Z →ₗ[E] E) (ι : F →+* E) (j : (Space E Z W ≃ₗ[E] Space E Z W) →* G)
  (hj : Function.Injective j) {A : Subgroup G} {B : Subgroup A}

include hj in
/-- The two families of matrices are required to lie in the image
of B in the ambient linear group. -/
theorem fixed_power (hx : ∀ a, j (upper ℓ W (ι a)) ∈ B.map A.subtype)
    (hy : ∀ a, j (lower ℓ W (ι a)) ∈ B.map A.subtype)
    {σ : A ≃* A} (hσ : Diagram σ B) (p : fixed σ →* T)
    (hk : p.ker ≤ Subgroup.center (fixed σ)) : PowerScalars T F 2 := by
  have hB : B.map A.subtype ≤ A := Subgroup.map_subtype_le B
  have hmem (g : G) (hg : g ∈ B.map A.subtype) : (⟨g,hB hg⟩ : A) ∈ B := by
    obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp hg
    exact ha
  let r := ((root ℓ W).restrict ι).map j hj
  have hu : ∀ a, r.x a ∈ B.map A.subtype := hx
  have ht : ∀ c, r.h c ∈ B.map A.subtype := torus_mem ℓ ι j hx hy
  let s := r.subgroup (K := A) (fun a => hB (hu a)) (fun c => hB (ht c))
  have hv : j (lower ℓ W 1) ∈ B.map A.subtype := by simpa only [map_one] using hy 1
  have hw : Witness s ⟨_,hB hv⟩ := by
    intro a ha he
    exact ((root_witness ℓ W).restrict ι |>.map j hj) a ha (congrArg Subtype.val he.eq)
  exact hw.power (fun a => hmem _ (hu a)) (fun c => hmem _ (ht c)) (hmem _ hv) hσ p hk

end GI.Chevalley
