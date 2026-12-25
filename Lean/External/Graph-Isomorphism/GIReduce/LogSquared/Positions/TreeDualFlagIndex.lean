module

public import GIReduce.LogSquared.Positions.TreeDualFlagUpdate

@[expose] public section

/-! # Deterministic choice of the first acceptable subspace -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open Module Function
open scoped _root_.Classical
namespace Flag
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
structure Index (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  n : ℕ
  row : Fin n → Submodule F V
  onto : Surjective row

namespace Index
variable (t : Index F V) (P : Submodule F V → Prop) (e : ∃ X, P X)

theorem found (e : ∃ X, P X) : ∃ m : ℕ, ∃ h : m < t.n, P (t.row ⟨m,h⟩) := by
  obtain ⟨X,h⟩ := e
  obtain ⟨j,rfl⟩ := t.onto X
  exact ⟨j.val,j.isLt,h⟩

def first (e : ∃ X, P X) : Fin t.n :=
  ⟨Nat.find (t.found P e),(Nat.find_spec (t.found P e)).choose⟩

abbrev select (e : ∃ X, P X) := t.row (t.first P e)

theorem valid : P (t.select P e) :=
  (Nat.find_spec (t.found P e)).choose_spec

theorem earlier (k : Fin t.n) (hk : k.val < (t.first P e).val) : ¬ P (t.row k) :=
  fun h => Nat.find_min (t.found P e) hk ⟨k.isLt,h⟩

variable {σ : G →* (V ≃ₗ[F] V)} {p : ℕ} [Finite V] (d : Track σ p)

abbrev added := t.select d.Accept d.exists_accept
abbrev nextHead := d.A ⊔ t.added d
abbrev rest := t.select (IsCompl (t.nextHead d)) (exists_isCompl _)

variable [Fact p.Prime] [CharP F p]
def next := d.advance (t.valid _ d.exists_accept)
  (t.valid (IsCompl (t.nextHead d)) (exists_isCompl _))

end Index

end Flag
end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
