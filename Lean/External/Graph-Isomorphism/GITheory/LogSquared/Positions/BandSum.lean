module

public import GITheory.LogSquared.Positions.BandProject

@[expose] public section

/-!
# Packaging the induced actions over unrelated local fields
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed
open GI.FiniteAlgebra GI.Position GI.Position.WreathAction Module
variable {G U X : Type} [Group G] [Group U] {f : G →* Wreath U X}

namespace Band
variable {D : Type} (B : D → Band f)

def packed : Named G D where
  E i := (B i).E
  V i := (B i).space
  dim _ := Module.Finite.of_finite
  action i := (B i).action

instance finite (i : D) : Finite ((packed B).E i) := (B i).finiteE

theorem dimension [Fintype D] : (packed B).dimensions =
    ∑ i, (B i).cells.card * finrank (B i).E (B i).V := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change finrank (B i).E ((B i).cells → (B i).V) = _
  have : FiniteDimensional (B i).E (B i).V := Module.Finite.of_finite
  rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul]

variable [Fintype X] [DecidableEq X] [Fintype D]

def fibers {s : ℕ} (hs : ∀ i, Nat.card (B i).pure ≤ 2^s)
    (hd : ∀ g x, g ∉ idle f x → ∃ i, (B i).Seen g x) :
    Fibers (packed B) f s where
  project i := (B i).project
  pure i := (B i).pure
  total i := (B i).total
  small := hs
  stable i := (B i).stable
  single i := (B i).single
  detects := hd

end Band
end Mixed

end GI.LogSquared.Positions
end

