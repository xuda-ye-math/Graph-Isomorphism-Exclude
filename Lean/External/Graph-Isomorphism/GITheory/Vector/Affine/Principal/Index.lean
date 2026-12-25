module

public import GITheory.Vector.Affine.Principal.Restriction

@[expose] public section

/-!
# Index budget for a field extension step

The image on D consists of automorphisms over E. Its size is bounded by
the relative field degree. The resource tracked along a chain of subgroup
restrictions is the prime-field dimension divided by the commutant degree.
-/

namespace GI.FiniteAlgebra.LinearRight

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)

theorem relative_index_bound {A : Type*} [Ring A] [Algebra F A]
    {E D : Subalgebra F A} [Finite D] (hE : IsField E) (hD : IsField D)
    (hle : E ≤ D) (q : G →* (D ≃ₐ[F] D))
    (hq : ∀ (g : G) (a : E), (q g (Subalgebra.inclusion hle a)).val = a.val) :
    q.ker.index * finrank F E ≤ finrank F D := by
  let _ : Field E := hE.toField
  let _ : Field D := hD.toField
  let f := Subalgebra.inclusion hle
  let _ : Algebra E D := f.toRingHom.toAlgebra
  let _ : IsScalarTower F E D := IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
  let lift (σ : q.range) : D →ₐ[E] D :=
    { σ.val.toAlgHom.toRingHom with
      commutes' := by
        intro a
        change σ.val (f a) = f a
        obtain ⟨g,hg⟩ := σ.property
        rw [← hg]
        exact Subtype.ext (hq g a) }
  have hi : Function.Injective lift := by
    intro σ τ h
    exact Subtype.ext (AlgEquiv.ext fun a => AlgHom.congr_fun h a)
  rw [Subgroup.index_ker,Nat.mul_comm,← finrank_mul_finrank F E D]
  exact Nat.mul_le_mul_left _ ((Nat.card_le_card_of_injective lift hi).trans
    (card_algHom_le_finrank E D D))

variable {D : Subalgebra F (End F V)} (hd : ρ.Normalizes D)

theorem field_index [Finite V] (hE : IsField (ρ.intertwiners ⊤)) (hD : IsField D)
    (hle : ρ.intertwiners ⊤ ≤ D) :
    (ρ.fieldAction hd).ker.index * finrank F (ρ.intertwiners ⊤) ≤ finrank F D := by
  have : Finite (End F V) := Finite.of_injective (fun T : End F V => (T : V → V))
    LinearMap.coe_injective
  apply relative_index_bound hE hD hle
  intro g a
  exact (ρ.intertwiners_iff _ _).mp a.property g⁻¹ (Subgroup.mem_top _)

theorem field_index_two [Finite G] (hlt : ρ.intertwiners ⊤ < D) :
    2 ≤ (ρ.fieldAction hd).ker.index := by
  have hn : (ρ.fieldAction hd).ker ≠ ⊤ := by
    intro he
    apply hlt.not_ge
    intro T ht
    apply (ρ.intertwiners_iff _ _).mpr
    intro g hg
    exact (ρ.fieldAction_ker hd g).mp (he.ge hg) T ht
  have h : 0 < (ρ.fieldAction hd).ker.index := Nat.card_pos (α := G ⧸ (ρ.fieldAction hd).ker)
  have h1 := mt Subgroup.index_eq_one.mp hn
  omega

end GI.FiniteAlgebra.LinearRight
