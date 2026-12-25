module

public import GIReduce.LogSquared.Positions.TreeCutRecursion
public import GIReduce.LogSquared.Positions.TreeSpaces

@[expose] public section

/-!
# Detect a proper cut using only the lifts of generators and their inverses
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (U : Blocks.Sections.Cover F F G V) {B X Y : Submodule F V} (hb : U.Stable B)

open MulOpposite GI.LogSquared.Classical.Natural

def operators (l : List G) : Subalgebra F (RowEnd F V) :=
  Algebra.adjoin F ((fun g => op (U.act g).toLinearMap) '' {g | g ∈ l ∨ g⁻¹ ∈ l})

variable (l : List G) (hl : listGroup l = ⊤)

include hl in
theorem stable_iff :
    Batch.Stable (operators U l) B ↔ U.Stable B := by
  constructor
  · intro h
    have move : ∀ g : G, g ∈ l ∨ g⁻¹ ∈ l → U.move B g ≤ B := by
      rintro g hg _ ⟨x,hx,rfl⟩
      exact h _ (Algebra.subset_adjoin ⟨g,hg,rfl⟩) x hx
    have hle : listGroup l ≤ U.spaces.stabilizer B := by
      apply (Subgroup.closure_le _).mpr
      intro g hg
      change U.move B g = B
      have he : U.move (U.move B g⁻¹) g = B := U.spaces.inv_act B g
      exact le_antisymm (move g (.inl hg))
        (he.ge.trans (U.monotone g (move g⁻¹ (.inr (by rwa [inv_inv])))))
    rw [hl] at hle
    exact fun g => hle (Subgroup.mem_top g)
  intro h a ha
  refine Algebra.adjoin_induction (p := fun z _ => ∀ x ∈ B, z.unop x ∈ B) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨g,_,rfl⟩ x hx
    exact (h g).le (show U.act g x ∈ U.move B g from ⟨x,hx,rfl⟩)
  · intro r x hx
    rw [Algebra.algebraMap_eq_smul_one]
    exact B.smul_mem r hx
  · intro a b _ _ h k x hx
    exact B.add_mem (h x hx) (k x hx)
  · intro a b _ _ h k x hx
    exact k _ (h x hx)

include hl in
theorem simple_iff :
    (∀ W, Batch.Stable (operators U l) W → W = ⊥ ∨ W = ⊤) ↔
      InnerIrreducible (projective U) (MonoidHom.id G) := by
  constructor
  · intro h W hW
    apply h W
    apply (stable_iff U l hl).mpr
    apply U.stable_of_le
    rintro g _ ⟨x,hx,rfl⟩
    exact hW g x hx
  intro h W hW
  have hs := (stable_iff U l hl).mp hW
  exact h W fun g x hx => (hs g).le ⟨x,hx,rfl⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

