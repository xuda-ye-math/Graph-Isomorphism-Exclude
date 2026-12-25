module

public import GIReduce.LogSquared.Coordinates.OrbitMatch

@[expose] public section

/-! # Detect a transported line by proportionality on a spanning list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
namespace Physical
variable {E V W Z : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] [AddCommGroup Z] [Module E Z]

variable (A : LineTable E V) (B : LineTable E W) (e : V ≃ₗ[E] W)

theorem byMinors [DecidableEq E] (i : A.Index) (j : B.Index) :
    A.Sends B e i j ↔
      ∀ x ∈ A.vectors, ∀ y ∈ A.vectors, A.read i x * B.read j (e y) =
        A.read i y * B.read j (e x) := by
  constructor
  · intro h x _ y _
    rw [h.value,h.value]
    ring
  intro h
  have hne : ∃ x ∈ A.vectors, A.read i x ≠ 0 := by
    by_contra! hh
    exact A.ne i (LinearMap.ext_on A.source hh)
  obtain ⟨x,hx,hv⟩ := hne
  have he : A.read i x • (B.read j).comp e.toLinearMap = B.read j (e x) • A.read i := by
    apply LinearMap.ext_on A.source
    intro y hy
    change A.read i x * B.read j (e y) = B.read j (e x) * A.read i y
    rw [h x hx y hy,mul_comm]
  intro y hy
  have hz : A.read i x * B.read j (e y) = B.read j (e x) * A.read i y :=
    LinearMap.congr_fun he y
  rw [hy,mul_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left hv

end Physical

end GI.LogSquared.Coordinates.Native
end
