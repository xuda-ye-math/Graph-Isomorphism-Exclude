module

public import GIReduce.LogSquared.Positions.ChartCut

@[expose] public section

/-!
# Exact right cosets for the cut kernel, including all row transporters
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

variable {r : ℕ} (B J : Short A w u r)

abbrev fullRow (B : Short A w u r) := region B.val

variable (s : List S) (hs : listGroup s = ⊤)

def sections := Family.cutBranches s (permute D η r) B J fullRow (watch D η B)

theorem cut_bound : (watch D η B).ker.index ≤ 48^(region B.val).card :=
  Family.cut_index (permute D η r) B fullRow (watch D η B)
    (D.lifted.observation_card (region B.val))

variable [Finite S]
include hs

theorem branch_count (hu : Fintype.card X ≤ u) :
    (sections D η B J s).length ≤ 48^u :=
  (Family.cut_count s (permute D η r) B J fullRow (watch D η B) hs
    (D.lifted.observation_card _)).trans
    (Nat.pow_le_pow_right (by decide) ((Finset.card_le_univ _).trans hu))

theorem branch_spec {q : GeneratorCoset S} (hq : q ∈ sections D η B J s) :
    (permute D η r).act B q.rep = J ∧
    listGroup q.generators = (watch D η B).ker.map (stabilizer D η B).subtype ∧
    q.generators.length ≤ 48^(region B.val).card *
      (2*(Fintype.card (Short A w u r)*(2*s.length))) :=
  branchCosets_spec _ _ _ _ _ _ _ _ hs (cut_bound D η B) q hq

theorem branch_cover (g : S) (hg : (permute D η r).act B g = J) :
    ∃ q ∈ sections D η B J s, g ∈ q.solutions :=
  branchCosets_cover _ _ _ _ _ _ _ _ hs (cut_bound D η B) g hg

end Chart

end Mixed
end GI.LogSquared.Positions
end

