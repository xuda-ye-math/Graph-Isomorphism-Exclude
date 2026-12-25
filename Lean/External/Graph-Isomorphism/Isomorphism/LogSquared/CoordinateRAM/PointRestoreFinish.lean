module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreBranch

@[expose] public section

/-! # Compress the merged subgroup before restoring the trial representative -/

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

theorem complete (u : ∀ i, G i →* Perm (m i)) (hu : ∀ i, Function.Injective (u i))
    (z : ∀ i, GeneratorCoset (G i)) (D : ∀ i, GI.Service.Domain (branch (z i)) (X i))
    (K : ∀ i, Subgroup (branch (z i))) (ks l : ∀ i, List (branch (z i)))
    (solve : ∀ i, branch (z i) → Option (GeneratorCoset (K i)))
    (hm : Num Γ m) (hz : Word Γ (fun i => Pullback.coset (u i) (z i)))
    (hk : PermList Γ (fun i => (ks i).map (act (u i) (z i))))
    (ht : PermList Γ (fun i => (l i).map (act (u i) (z i))))
    (hs : Word (Γ.bindFin fun i => (l i).length) (fun w =>
      Solvable.reply ((act (u w.1) (z w.1)).comp (K w.1).subtype)
        (solve w.1 ((l w.1).get w.2)))) :
    Word Γ (fun i => Solvable.reply (u i)
      (finish (branch (z i)).subtype (z i).rep
        (retain (D i).ρ (D i).points (restore (ks i) (K i) (l i) (solve i))))) := by
  let v := fun i => act (u i) (z i)
  have hv : ∀ i, Function.Injective (v i) := fun i => (hu i).comp (branch (z i)).subtype_injective
  have b := assemble v (fun i => branchRaw (u i) (hu i) (z i)) K ks l solve hm hk ht hs
  have c := keepReply v hv (fun i => (D i).ρ) (fun i => (D i).faithful)
    (fun i => (D i).points) (fun i => (D i).covers)
    (fun i => restore (ks i) (K i) (l i) (solve i)) hm b
  exact RestoreRAM.finalTail u (fun i => (branch (z i)).subtype) (fun i => (z i).rep)
    (fun i => retain (D i).ρ (D i).points (restore (ks i) (K i) (l i) (solve i)))
    hm (Pullback.parts u z hm hz).2 c

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
