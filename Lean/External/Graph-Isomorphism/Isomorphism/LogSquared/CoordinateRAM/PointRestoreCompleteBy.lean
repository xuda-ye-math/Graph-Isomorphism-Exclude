module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreOnList

@[expose] public section

/-! # Install a local solver before instantiating the transversal -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction
open GI.LogSquared.Positions.Mixed.Chart GI.RAM.ShortRead

variable {G X : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {m : α → ℕ}

theorem completeBy (u : ∀ i, G i →* Perm (m i)) (hu : ∀ i, Function.Injective (u i))
    (z : ∀ i, GeneratorCoset (G i)) (D : ∀ i, GI.Service.Domain (branch (z i)) (X i))
    (K : ∀ i, Subgroup (branch (z i))) (ks l : ∀ i, List (branch (z i)))
    (solve : ∀ i, branch (z i) → Option (GeneratorCoset (K i)))
    (hm : Num Γ m) (hz : Word Γ (fun i => Pullback.coset (u i) (z i)))
    (hk : PermList Γ (fun i => (ks i).map (act (u i) (z i))))
    (ht : PermList Γ (fun i => (l i).map (act (u i) (z i))))
    (one : ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ g : ∀ i, branch (z (e i)), Scan.Table Δ (fun i => act (u (e i)) (z (e i)) (g i)) →
        Word Δ (fun i => Solvable.reply
          ((act (u (e i)) (z (e i))).comp (K (e i)).subtype) (solve (e i) (g i)))) :
    Word Γ (fun i => Solvable.reply (u i)
      (finish (branch (z i)).subtype (z i).rep
        (retain (D i).ρ (D i).points (restore (ks i) (K i) (l i) (solve i))))) := by
  exact complete u hu z D K ks l solve hm hz hk ht
    (onList (fun i => act (u i) (z i)) K l solve hm ht one)

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
