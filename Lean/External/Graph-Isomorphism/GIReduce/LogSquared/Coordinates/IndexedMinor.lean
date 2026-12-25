module

public import GIReduce.LogSquared.Coordinates.Minors

@[expose] public section

/-! # Read all two-by-two minors in a prescribed order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
namespace Physical
variable {E V W Z : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] [AddCommGroup Z] [Module E Z]

theorem indexedMinor [DecidableEq E] (A : LineTable E V) (e : V ≃ₗ[E] V)
    {k t : ℕ} (b : A.forms.length = k)
    (u : Fin k → Module.Dual E V) (v : Fin t → V)
    (hu : ∀ i, A.read (i.cast b.symm) = u i)
    (hv : ∀ x, v x ∈ A.vectors)
    (hs : ∀ w ∈ A.vectors, ∃ x, v x = w) (m n : ℕ) :
    related A A e m n ↔
      ∃ i j : Fin k, i.val = m ∧ j.val = n ∧
        ∀ x y, u i (v x) * u j (e (v y)) = u i (v y) * u j (e (v x)) := by
  have key (i j : Fin k) :
      A.Sends A e (i.cast b.symm) (j.cast b.symm) ↔
        ∀ x y, u i (v x) * u j (e (v y)) = u i (v y) * u j (e (v x)) := by
    rw [byMinors,hu,hu]
    constructor
    · exact fun h x y => h _ (hv x) _ (hv y)
    intro h x hx y hy
    obtain ⟨i,rfl⟩ := hs x hx
    obtain ⟨j,rfl⟩ := hs y hy
    exact h i j
  constructor
  · rintro ⟨i,j,rfl,rfl,h⟩
    exact ⟨i.cast b,j.cast b,rfl,rfl,(key _ _).mp h⟩
  rintro ⟨i,j,rfl,rfl,h⟩
  exact ⟨i.cast b.symm,j.cast b.symm,rfl,rfl,(key i j).mpr h⟩

end Physical

end GI.LogSquared.Coordinates.Native
end
