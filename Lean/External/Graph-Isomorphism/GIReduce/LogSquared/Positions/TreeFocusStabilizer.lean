module

public import GIReduce.LogSquared.Positions.TreeFocusSection

@[expose] public section

/-!
# Identify the restricted stabilizers with the precise row groups tested by the batch
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
namespace Focus
variable {G H I : Type} [Group G] [Group H] (A : Named G I)
    (φ : H →* G) (B : Finset I)
variable [DecidableEq I] (L : Subgroup H) {t k : ℕ}

abbrev marksAt (t k : ℕ) := (onRows A B t k).comap φ

theorem row_image (x : (names A (φ.comp L.subtype) B).Frame)
    (hx : (names A (φ.comp L.subtype) B).allowed t k x) :
    ((names A (φ.comp L.subtype) B).row x).map L.subtype =
    (marksAt A φ B t k).stabilizer (index A _ B x hx) ⊓ L := by
  ext g
  rw [Subgroup.mem_inf]
  have he (u : H) : u ∈ (marksAt A φ B t k).stabilizer (index A _ B x hx) ↔
      φ u ∈ A.row (widen A (φ.comp L.subtype) B x) := by
    erw [← onRows_stabilizer A B t k (index A _ B x hx)]
    rfl
  rw [he]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨(row_iff A _ B x u).mp hu,u.property⟩
  · rintro ⟨h,hg⟩
    exact ⟨⟨g,hg⟩,(row_iff A _ B x _).mpr h,rfl⟩

end Focus
end Batch

end Mixed
end GI.LogSquared.Positions
end

