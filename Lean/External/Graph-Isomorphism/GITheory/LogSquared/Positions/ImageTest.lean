module

public import GITheory.LogSquared.Positions.Irreducible
public import GITheory.Group.Linear.Local

@[expose] public section

/-!
# Passing to the faithful linear image without changing the tuple
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

def Sees (p : J →* T) (n : ℕ) : Prop :=
  ∃ l : List V, l.length ≤ n ∧ ∃ t : T, ∀ g : J, (∀ v ∈ l, g.val v = v) → p g ≠ t

variable {H : Type} [Group H] (ρ : LinearRight E H V) (p : H →* T)

def matrix : H →* (V ≃ₗ[E] V) where
  toFun g := LinearEquiv.ofBijective _ (ρ.bijective g⁻¹)
  map_one' := LinearEquiv.ext fun v => by
    change ρ.act (1 : H)⁻¹ v = v
    rw [inv_one,ρ.act_one]
  map_mul' g h := LinearEquiv.ext fun v => by
    change ρ.act (g*h)⁻¹ v = ρ.act g⁻¹ (ρ.act h⁻¹ v)
    rw [mul_inv_rev,ρ.act_mul]

theorem matrix_ker : (matrix ρ).ker = ρ.vectors.toPerm.ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  exact ⟨fun h => Equiv.Perm.ext fun v => DFunLike.congr_fun h v,
    fun h => LinearEquiv.ext fun v => DFunLike.congr_fun h v⟩

theorem image_irreducible [Nontrivial V] (hi : Irreducible ρ) :
    Linear.Irreducible (matrix ρ).range.subtype := by
  apply Linear.Irreducible.range
  refine ⟨inferInstance,fun U hu => hi U ?_⟩
  intro g
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have hm : ρ.act (g⁻¹)⁻¹ x ∈ U := hu g⁻¹ x hx
    rwa [inv_inv] at hm
  · intro x hx
    exact ⟨_,hu g x hx,ρ.vectors.inv_act x g⟩

theorem from_image (hp : Function.Surjective p) (hk : ρ.vectors.toPerm.ker ≤ p.ker)
    (h : ∀ q : (matrix ρ).range →* T, Function.Surjective q → Sees q n) :
    Detect ρ p n := by
  obtain ⟨q,hq,he⟩ := Simple.descend_range (matrix ρ) p hp ((matrix_ker ρ).le.trans hk)
  obtain ⟨l,hl,t,ht⟩ := h q hq
  refine ⟨l,hl,t,fun g hg => ?_⟩
  rw [← he]
  exact ht _ fun v hv => (ρ.vectors.act_eq_iff v v g).mp (hg v hv)

end Test

end GI.LogSquared.Positions
end

