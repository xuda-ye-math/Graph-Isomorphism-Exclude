module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRowPrice

@[expose] public section

/-! # Return left representatives in the order of the right coset scan -/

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

include hn in
theorem inverse (t : ∀ i, List (J i)) (ht : PermList Γ (fun i => (t i).map (f i))) :
    Archive.Visible Γ (fun i g => (Codec.permutation (n i)).put (f i g))
      (fun i => (t i).map (·⁻¹)) := by
  have m := Atom.Probe.count (l := t) (f := fun i => ⇑(f i)) ht
  have g := Atom.Probe.entries (l := t) (f := fun i => ⇑(f i)) ht hn
  refine Archive.map t (fun _ => (·⁻¹)) m ?_
  apply Word.congr (g.inv (hn.liftFin (fun i => (t i).length)))
  intro z
  dsimp only
  rw [map_inv]

variable (K : ∀ i, Subgroup (J i))

def Test (Γ : Formula.Context α) :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, J (e i), Scan.Table Δ (fun i => f (e i) (g i)) →
      Num Δ (fun i => bit (g i ∈ K (e i)))

include hn in
theorem matchesOfTest (h : Test f K Γ) :
    Seed.Matches Γ (fun i => cosets (K i)) (fun _ => QuotientGroup.mk 1) f := by
  intro β Δ e p hp g z hg hz
  have n' := hn.pull e p hp
  have w : Scan.Table Δ (fun i => f (e i) (g i * (z i)⁻¹)) :=
    Word.congr (hg.mul (hz.inv n') n') fun i => by dsimp only; rw [map_mul,map_inv]
  exact (h (e := e) ⟨p,hp⟩ _ w).congr fun i =>
    congrArg bit (propext (cosets_iff (K (e i)) (g i) (z i)).symm)

end RowScan

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
