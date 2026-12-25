module

public import GITheory.LogSquared.Dense.Special

@[expose] public section

/-!
# Additive fibers and one-coordinate projections

No linearity over the matrix field is assumed for the intersections
with a subgroup. Their underlying additive groups suffice.
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
variable {X Y : Type} [AddCommGroup X] {b : ℕ}

theorem fiber_bound [Finite X] [Finite Y] (A K : AddSubgroup X) (p : A → Y)
    (h : ∀ u v, p u = p v → u.val - v.val ∈ K) :
    Nat.card A ≤ Nat.card K * Nat.card Y := by
  classical
  let rep : Y → A := fun y => if h : ∃ u, p u = y then h.choose else 0
  have he (u : A) : p (rep (p u)) = p u := by
    have hx : ∃ v, p v = p u := ⟨u,rfl⟩
    simp only [rep,dite_eq_left hx,hx.choose_spec]
  let enc : A → K × Y := fun u => (⟨_,h u _ (he u).symm⟩,p u)
  have hinj : Function.Injective enc := by
    intro u v huv
    have h₁ : p u = p v := congrArg Prod.snd huv
    have h₂ : u.val - (rep (p u)).val = v.val - (rep (p v)).val :=
      congrArg (fun z : K × Y => z.1.val) huv
    rw [h₁] at h₂
    exact Subtype.ext (sub_left_injective h₂)
  exact (Nat.card_le_card_of_injective _ hinj).trans_eq (Nat.card_prod _ _)

variable (A : AddSubgroup (Fin b → X))

def project (i : Fin b) : AddSubgroup X := A.map (Pi.evalAddMonoidHom _ i)

theorem projected (i : Fin b) (x : X) : x ∈ project A i ↔ ∃ u ∈ A, u i = x := Iff.rfl

theorem split_bound [Finite X] (K : AddSubgroup (Fin b → X)) (i : Fin b)
    (h : ∀ u ∈ A, u i = 0 → u ∈ K) :
    Nat.card A ≤ Nat.card K * Nat.card (project A i) := by
  let p : A → project A i := fun u => ⟨u.val i, (projected A i _).mpr ⟨_,u.property,rfl⟩⟩
  refine fiber_bound A K p fun u v he => h _ (A.sub_mem u.property v.property) ?_
  exact sub_eq_zero.mpr (congrArg Subtype.val he)

end GI.LogSquared.Dense
