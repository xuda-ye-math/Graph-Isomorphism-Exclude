module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixInverse

@[expose] public section

/-! # One subgroup test supplies both requested lists -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PrefixRead

open GI.Position.Batches GI.RAM.First.Affine.Chart
namespace RowScan
variable {J : α → Type} [∀ i, Group (J i)] {n : α → ℕ}
    (f : ∀ i, J i →* Perm (n i)) (hn : Num Γ n)

variable [∀ i, Finite (J i)] {c : α → ℕ}

include hn in
theorem lists (K : ∀ i, Subgroup (J i)) (s : ∀ i, List (J i))
    (check : ∀ i, J i → Bool) (ok : ∀ i g, check i g = true ↔ g ∈ K i)
    (hc : Num Γ c) (hs : PermList Γ (fun i => (s i).map (f i)))
    (bound : ∀ i, (K i).index ≤ c i) (h : Test f K Γ) :
    Archive.Visible Γ (fun i g => (Codec.permutation (n i)).put (f i g))
      (fun i => (tails (K i) (check i) (ok i) (s i) (c i)).map (·⁻¹)) ∧
    PermList Γ (fun i => (smallGenerators (K i) (check i) (ok i) (s i) (c i)).map (f i)) := by
  have hm : Seed.Matches Γ (fun i => cosets (K i)) (fun _ => QuotientGroup.mk 1) f :=
    matchesOfTest f hn K h
  exact ⟨inverse f hn _ (Solvable.Selection.tails_word K f s check ok hn hc hs bound hm),
    Solvable.Selection.small_word K f s check ok hn hc hs bound hm⟩

end RowScan

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
