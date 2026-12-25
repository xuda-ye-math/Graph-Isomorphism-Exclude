module

public import Isomorphism.LogSquared.CoordinateRAM.PointNameMerge
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Translate

@[expose] public section

/-! # Return the kernel generators on each successful trial before merging -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

variable {G : α → Type} [∀ i, Group (G i)] {m : α → ℕ}

theorem assemble (u : ∀ i, G i →* Perm (m i))
    (raw : ∀ i (zs : List (Option (GeneratorCoset (G i)))),
      Listed.Merge.raw (m i) (Codec.nat.put zs.length ++ zs.flatMap (Solvable.reply (u i))) =
        Solvable.reply (u i) (GeneratorCoset.merge zs))
    (K : ∀ i, Subgroup (G i)) (ks l : ∀ i, List (G i))
    (solve : ∀ i, G i → Option (GeneratorCoset (K i)))
    (hm : Num Γ m) (hk : PermList Γ (fun i => (ks i).map (u i)))
    (ht : PermList Γ (fun i => (l i).map (u i)))
    (hs : Word (Γ.bindFin fun i => (l i).length) (fun z =>
      Solvable.reply ((u z.1).comp (K z.1).subtype) (solve z.1 ((l z.1).get z.2)))) :
    Word Γ (fun i => Solvable.reply (u i) (restore (ks i) (K i) (l i) (solve i))) := by
  have hn := Atom.Probe.count (l := l) (f := fun i => ⇑(u i)) ht
  have hg := Atom.Probe.entries (l := l) (f := fun i => ⇑(u i)) ht hm
  refine rowMerge u raw l (fun i t => bringBack (ks i) (K i).subtype t (solve i t)) hm hn ?_
  let n := fun i => (l i).length
  exact RestoreRAM.translate (Γ := Γ.bindFin n) (fun z => u z.1) (fun z => (K z.1).subtype)
    (fun z => ks z.1) (fun z => (l z.1).get z.2) (fun z => solve z.1 ((l z.1).get z.2))
    (hm.liftFin n) (hk.liftFin n) hg hs

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
