module

public import GITheory.LogSquared.Classical.MatrixList
public import GITheory.LogSquared.Classical.FourthTarget

@[expose] public section

/-!
# Rational output of the symplectic and unitary fixed-space searches
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module GI.FiniteAlgebra Natural

variable {E X : Type} [Field E] [DecidableEq E]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {T : Type} [Group T] {J : Subgroup (MulAut T)}

def FourthLists {G A : Type} [Group G] [Fintype A] [DecidableEq A] [MulAction G A]
    (τ : G →* (X ≃ₗ[E] X)) (Q : ProjectiveRight E J X) (t : List G) : Prop :=
  ∀ {u : List A}, (∀ x, x ∈ u) →
  ∀ {v : List (Fourth E X)} (hv : Spans E v),
  ∀ {forms : List (Dual E (Fourth E X))}, Spans E forms →
  ∀ {gens : List J}, listGroup gens = ⊤ →
    let R := dualAction (squareRight (squareRight Q))
    let a := searchLength (Fintype.card A) (finrank E X)
    FourthLines Q
      (unpair (fixedList (squareAction (squareAction τ)) R t (tuples u a) hv forms gens
        ((finrank E X)^(768 + 8*GI.CFSG.Scale.outerPower))))

theorem Lists.fourth {G A : Type} [Group G] [Fintype A] [DecidableEq A] [MulAction G A]
    {τ : G →* (X ≃ₗ[E] X)} {Q : ProjectiveRight E J X} {t : List G}
    (h : Lists (A := A) τ Q t) : FourthLists (A := A) τ Q t := by
  intro u hu v hv forms hf gens hg
  exact from_fixed Q (h hu hv hf hg)

end GI.LogSquared.Classical.Twist.Data
