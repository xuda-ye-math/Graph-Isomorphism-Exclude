module

public import GIReduce.LogSquared.Positions.BlockShorten

@[expose] public section

/-!
# The source intersection is stable under the returned subgroup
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
variable (U : Cover A k G Z)

def restrict (H : Subgroup G) : Cover A k H Z where
  act g := U.act g.val
  twist g := U.twist g.val
  compatible g := U.compatible g.val
  unit g t := U.unit g.val t.val

theorem stable_restrict (H : Subgroup G) (hb : U.Stable B) :
    (U.restrict H).Stable B := fun g => hb g.val

theorem move_sup (X Y : Submodule A Z) (g : G) :
    U.move (X ⊔ Y) g = U.move X g ⊔ U.move Y g := by
  refine le_antisymm ?_ (sup_le (U.monotone g le_sup_left) (U.monotone g le_sup_right))
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  exact Submodule.mem_sup.mpr ⟨_,⟨_,hx,rfl⟩,_,⟨_,hy,rfl⟩,(map_add (U.act g) x y).symm⟩

theorem move_top (g : G) : U.move ⊤ g = ⊤ :=
  (U.stable_of_le (C := ⊤) (fun _ => le_top)) g

variable (hb : U.Stable B) (c : GeneratorCoset G)
    (hc : c.solutions = {g | U.move (X ⊓ B) g = Y ⊓ B})

include hc in
theorem source_fixed : (U.restrict (Tail.group c)).Stable (X ⊓ B) := by
  have ht : U.move (X ⊓ B) c.rep = Y ⊓ B := by
    show c.rep ∈ {g | U.move (X ⊓ B) g = Y ⊓ B}
    rw [← hc]
    exact mem_rightSet_self _ _
  intro g
  apply U.move_inj c.rep
  change U.move (U.move (X ⊓ B) g.val) c.rep = U.move (X ⊓ B) c.rep
  rw [← U.move_mul,ht]
  show g.val*c.rep ∈ {g | U.move (X ⊓ B) g = Y ⊓ B}
  rw [← hc, GeneratorCoset.solutions, mem_rightSet, mul_inv_cancel_right]
  exact g.property

include hb hc in
theorem required (g : G) (he : U.move X g = Y) : g ∈ c.solutions := by
  rw [hc, Set.mem_ofPred_eq,U.move_inf,he,hb g]

include hb hc in
theorem aligned (hy : Y ⊔ B = ⊤) :
    Aligned (X ⊓ B) B (U.move Y c.rep⁻¹) := by
  constructor
  · rw [← hb c.rep⁻¹,← U.move_sup,hy,U.move_top]
  · rw [← hb c.rep⁻¹,← U.move_inf, hb c.rep⁻¹]
    apply (U.spaces.act_eq_iff _ _ _).mp
    change c.rep ∈ {g | U.move (X ⊓ B) g = Y ⊓ B}
    rw [← hc]
    exact mem_rightSet_self _ _

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

