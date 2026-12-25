module

public import GIReduce.LogSquared.Positions.BlockSectionEntry

@[expose] public section

/-!
# Bounding the actual child list without a supplied section dimension
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module
variable {A Z : Type} [Ring A] [AddCommGroup Z] [Module A Z]
    {C B X Y : Submodule A Z}

variable {k G : Type} [Field k] [Group G] [Module k Z]

namespace Cover
variable (U : Cover A k G Z) [Algebra k A] [IsScalarTower k A Z]

open GI.FiniteAlgebra.Transport
variable [FiniteDimensional k Z] (h : C ≤ B) (hc : U.Stable C) (hb : U.Stable B)
    (hx : Aligned C B X) (hy : Aligned C B Y) {x : Z} (hgen : X = Submodule.span A {x})
    (l : List G) (hl : listGroup l = ⊤) (hn : 2^l.length ≤ Nat.card G)

variable (next : Lifts.Call k (project h) → Stack.Reply (U.question h hc hb hx hy))

open FrameTree.Levels

theorem branch_price :
    squares (U.sizes h hc hb hx hy l next hgen hl hn) ≤ 4*(finrank k B)^2 ∧
    ∀ n ∈ U.sizes h hc hb hx hy l next hgen hl hn, n ≤ finrank k Z := by
  obtain ⟨ha,hh⟩ := height_le k h _ (generator hx.sum hgen)
  rw [U.sizes_eq]
  split
  · exact ⟨Nat.zero_le _,by simp⟩
  · rename_i he
    have hpos := hh (Nat.pos_of_ne_zero he)
    have he' : height k h+1 ≤ 2*finrank k B := by omega
    constructor
    · change (height k h+1)^2 + 0 ≤ _
      rw [add_zero]
      exact (Nat.pow_le_pow_left he' 2).trans_eq (by ring)
    · simpa using (show height k h+1 ≤ finrank k Z by omega)

theorem branch_grade {F E : Type} [Field F] [Group E] {N : Subgroup E} [N.Normal]
    (d : Grade F N) (he : d.affine = height k h) :
    U.sizes h hc hb hx hy l next hgen hl hn = d.line := by
  rw [U.sizes_eq, Grade.line, he]

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

