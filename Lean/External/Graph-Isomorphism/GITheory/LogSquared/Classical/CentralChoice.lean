module

public import GITheory.LogSquared.Classical.CentralEigen

@[expose] public section

/-!
# A character nontrivial on the prescribed central parameter
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module Multiplicative

variable {K V G Z : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    [FiniteDimensional K V] [AddCommGroup Z]

noncomputable def actionOn (σ : G →* (V ≃ₗ[K] V)) (W : Submodule K V)
    (h : Stable (fun g => σ g) W) : G →* (W ≃ₗ[K] W) where
  toFun := restrictTo (fun g => σ g) W h
  map_one' := by
    ext x
    change σ 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g k := by
    ext x
    change σ (g*k) x.val = σ g (σ k x.val)
    rw [map_mul]
    rfl

variable (ρ : Multiplicative Z →* (V ≃ₗ[K] V))

theorem common_scalar [IsAlgClosed K] [Nontrivial V] :
    ∃ (χ : Multiplicative Z →* Kˣ) (x : V), x ≠ 0 ∧ ∀ z, ρ z x = (χ z : K) • x := by
  obtain ⟨W,h,hn,hs⟩ := minimal (fun z : Z => ρ (ofAdd z))
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hn
  let σ := actionOn ρ W (fun z => h z.toAdd)
  have c : ∀ z, ∃ a : K, ∀ x, σ z x = a • x := by
    intro z
    exact simple_abelian (fun u : Z => σ (ofAdd u)) hs
      (fun u v x => central_commute σ _ _ x) z.toAdd
  obtain ⟨χ,hχ⟩ := scalar_character σ c
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  exact ⟨χ,x.val,fun h0 => hx (Subtype.ext h0),fun z => congrArg Subtype.val (hχ z x)⟩

def weightSpace (χ : Multiplicative Z →* Kˣ) : Submodule K V where
  carrier := {x | ∀ z, ρ z x = (χ z : K) • x}
  add_mem' := fun {x y} hx hy z => by rw [map_add,hx,hy,smul_add]
  zero_mem' := fun z => by rw [map_zero,smul_zero]
  smul_mem' := fun c x hx z => by rw [map_smul,hx,smul_comm]

theorem choose_central [IsAlgClosed K] [Finite Z] (hc : (Nat.card Z : K) ≠ 0)
    (z : Multiplicative Z) (hz : ρ z ≠ 1) :
    ∃ χ : Multiplicative Z →* Kˣ, χ z ≠ 1 ∧ weightSpace ρ χ ≠ ⊥ := by
  let d := (ρ z).toLinearMap - (LinearMap.id : End K V)
  let W := LinearMap.range d
  have hn : W ≠ ⊥ := by
    intro h
    apply hz
    apply LinearEquiv.ext
    intro x
    have hx : ρ z x - x ∈ W := ⟨x,rfl⟩
    rw [h,Submodule.mem_bot] at hx
    exact sub_eq_zero.mp hx
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hn
  have hw : Stable (fun g => ρ g) W := by
    rintro g _ ⟨x,rfl⟩
    refine ⟨ρ g x,?_⟩
    change ρ z (ρ g x) - ρ g x = ρ g (ρ z x - x)
    rw [map_sub,central_commute]
  obtain ⟨χ,x,hx,hχ⟩ := common_scalar (actionOn ρ W hw)
  have hx' : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  have he : ∀ g, ρ g x.val = (χ g : K) • x.val :=
    fun g => congrArg Subtype.val (hχ g)
  refine ⟨χ,?_,fun h => hx' (show x.val ∈ (⊥ : Submodule K V) from
    h ▸ (show x.val ∈ weightSpace ρ χ from he))⟩
  intro h
  have hfix := he z
  rw [h,Units.val_one,one_smul] at hfix
  obtain ⟨y,hy⟩ := x.property
  change ρ z y - y = x.val at hy
  rw [← hy] at hx' hfix
  exact difference_moved ρ hc z hx' hfix

end GI.LogSquared.Classical.Twist.Data
