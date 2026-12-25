module

public import GIReduce.LogSquared.Positions.TreeDualPrice

@[expose] public section

/-!
# Realize both charged actions and synchronize the simple quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open Function Module GI.LogSquared.Models Discrepancy
variable {F V T : Type} [Field F] [AddCommGroup V] [Module F V] [Group T]
    {J : Subgroup (V ≃ₗ[F] V)} (q : J →* T)

variable [Finite V] {p n : ℕ} (ho : Surjective q)
    (hz : q.ker ≤ center J) (C : NaturalCover T p n)

variable [Finite F] [IsSimpleGroup T] {r : ℕ}

theorem coupled_price (hi : Irreducible J.subtype) (hl : 2^(sectionBits r) < Nat.card T)
    (hw : finrank F V * Nat.clog 2 (Nat.card F) ≤ r) :
    Price (couple q ho hz C) (finrank F V * Nat.clog 2 (Nat.card F)) r :=
  price _ hl hw (natural_width q ho C)
    ((card_le_of_le hz).trans ((scalar_order hi).trans (space_bits F V)))
    (first_size q ho hz C)

structure Tagged (T : Type) [Group T] (F V : Type) [Field F] [AddCommGroup V]
    [Module F V] (p n r : ℕ) where
  pair : Paired T p n
  ψ : pair.position →* (V ≃ₗ[F] V)
  central : ψ.ker ≤ center pair.position
  kernel : ψ.ker = pair.first.ker
  irreducible : Irreducible ψ
  cost : Price pair (finrank F V * Nat.clog 2 (Nat.card F)) r

def tagged (hi : Irreducible J.subtype) (hl : 2^(sectionBits r) < Nat.card T)
    (hw : finrank F V * Nat.clog 2 (Nat.card F) ≤ r) : Tagged T F V p n r where
  pair := couple q ho hz C
  ψ := inherited q ho hz C
  central := inherited_kernel q ho hz C
  kernel := by
    ext g
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    exact ⟨fun h => J.subtype_injective h,fun h => congrArg J.subtype h⟩
  irreducible := by
    refine ⟨hi.nontrivial,?_⟩
    intro U h
    apply hi.invariant
    intro g
    obtain ⟨x,rfl⟩ := (couple q ho hz C).first_onto g
    exact h x
  cost := coupled_price q ho hz C hi hl hw

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

