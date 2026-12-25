module

public import GITheory.LogSquared.Polar.Common
public import GIReduce.LogSquared.Tables.Half

@[expose] public section

/-!
# A hyperbolic chart discharges the supported-family obligation

The actual point stabilizer supplies both shear families. They fix the
kernel of the projection onto the two surviving summands.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Residual
open GI.Tables GI.LogSquared.Polar GI.LogSquared.Dense Module
open scoped MatrixGroups
variable {F T V Z : Type} [Field F] [Group T] [AddCommGroup V] [Module F V]
    [AddCommGroup Z] [Module F Z] {n m k l : ℕ}
    (ρ : T →* V ≃ₗ[F] V) (τ : RightAction T (Fin n)) (i : Fin n)
    (C : Chart F T Z l) (e : V ≃ₗ[F] Whole F Z l)
    (hc : ∀ g v, e (ρ g v) = C.rep g (e v))

theorem kernel_bound [FiniteDimensional F V] (f : V →ₗ[F] Vec F k × Vec F k) :
    finrank F V - finrank F f.ker ≤ 2*k := by
  have hu := f.range.finrank_le
  change finrank F f.range ≤ finrank F ((Fin k → F) × (Fin k → F)) at hu
  rw [finrank_prod,finrank_pi,Fintype.card_fin] at hu
  have ht := f.finrank_range_add_finrank_ker
  omega

theorem base_supported (D : Block F l k)
    (h : Linear.Supports ((τ.comap C.levi).stabilizer i) D) (g : SL(k,F)) :
    C.base D g ∈ τ.stabilizer i := by
  obtain ⟨x,hx,he⟩ := h g
  have hh : x = Polar.extend D g := Subtype.ext he
  subst x
  exact hx

variable [Finite F] [Finite T] [FiniteDimensional F V]

include hc in
theorem fromChart (D : Block F l k) (h : Linear.Supports ((τ.comap C.levi).stabilizer i) D)
    (hk : 4 ≤ k) (ht : n < Nat.card F^(k.choose 2)) : Family ρ τ i k := by
  let f := (C.read D).comp e.toLinearMap
  have hs := (Service.stab_bound τ i).trans_eq (Nat.card_fin n)
  refine ⟨f.ker,kernel_bound f,Chart.Parameters F k,C.enumerate D,C.injective D,
    Chart.parameters.ge,C.member D (base_supported τ i C D h) hk (hs.trans_lt ht),?_⟩
  intro a x hx
  apply e.injective
  rw [hc,C.fixed D a _ (show C.read D (e x) = 0 from hx)]

include hc in
theorem chart_halves (hl : 2*l ≤ finrank F V) (hu : finrank F V ≤ 2*l+2) :
    Halves ρ τ i :=
  ⟨l,hl,hu,C.levi,fun _ _ D => fromChart ρ τ i C e hc D⟩

end GI.LogSquared.Star.Residual
