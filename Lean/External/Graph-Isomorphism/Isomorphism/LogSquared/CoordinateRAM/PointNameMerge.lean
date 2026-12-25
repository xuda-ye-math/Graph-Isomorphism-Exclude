module

public import Isomorphism.LogSquared.CoordinateRAM.NameMerge
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-! # Shift successful name branches on the right and merge in transversal order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.RAM.First.Affine.Chart

variable (a : PointBoard)

theorem nameRaw (zs : List (Option (GeneratorCoset a.upper))) :
    Listed.Merge.raw a.points.length
      (Codec.nat.put zs.length ++ zs.flatMap (Solvable.reply a.faithfulAction)) =
      Solvable.reply a.faithfulAction (GeneratorCoset.merge zs) := by
  let R : Numbered a.points.length a.points.length a.upper :=
    { action := a.faithfulAction
      injective := a.upper_injective
      gens := a.sources
      generated := a.sources_top
      classBound := GI.GammaHat.of_injective _ a.upper_injective (GI.GammaHat.perm (by simp)) }
  have eq := Listed.Merge.raw_eq R zs
  rw [Listed.Merge.stream_eq] at eq
  exact eq

abbrev stabilizerAction := a.faithfulAction.comp a.fixedGroup.subtype
abbrev BranchAnswers := a.upper → Option (GeneratorCoset a.fixedGroup)
abbrev joinedReply (solve : a.BranchAnswers) :=
  GI.Position.Batches.restore [] a.fixedGroup a.representatives solve

theorem restoreList {G : α → Type} [∀ i, Group (G i)] {m : α → ℕ}
    (u : ∀ i, G i →* Perm (m i))
    (raw : ∀ i (zs : List (Option (GeneratorCoset (G i)))),
      Listed.Merge.raw (m i) (Codec.nat.put zs.length ++ zs.flatMap (Solvable.reply (u i))) =
        Solvable.reply (u i) (GeneratorCoset.merge zs))
    (K : ∀ i, Subgroup (G i)) (l : ∀ i, List (G i))
    (solve : ∀ i, G i → Option (GeneratorCoset (K i)))
    (hm : Num Γ m) (ht : PermList Γ (fun i => (l i).map (u i)))
    (hs : Word (Γ.bindFin fun i => (l i).length) (fun z =>
      Solvable.reply ((u z.1).comp (K z.1).subtype) (solve z.1 ((l z.1).get z.2)))) :
    Word Γ (fun i => Solvable.reply (u i) (GI.Position.Batches.restore [] (K i) (l i) (solve i))) := by
  have hn := Atom.Probe.count (l := l) (f := fun i => ⇑(u i)) ht
  have hg := Atom.Probe.entries (l := l) (f := fun i => ⇑(u i)) ht hm
  refine rowMerge u raw l (fun i t => bringBack [] (K i).subtype t (solve i t)) hm hn ?_
  let n := fun i => (l i).length
  apply Word.congr (Solvable.shift (Γ := Γ.bindFin n) (fun z => u z.1) (fun z => (K z.1).subtype)
    (fun z => (l z.1).get z.2) (fun z => solve z.1 ((l z.1).get z.2))
    (hm.liftFin fun i => (l i).length) hg hs)
  intro z
  simp only [bringBack,Dispatch.Result.shift,List.nil_append]

theorem Names.merge (h : Names Γ x) (solve : ∀ i, (x i).BranchAnswers)
    (ht : PermList Γ (fun i => (x i).representatives.map (x i).faithfulAction))
    (hs : Word (Γ.bindFin fun i => (x i).representatives.length) (fun z =>
      Solvable.reply (x z.1).stabilizerAction (solve z.1 ((x z.1).representatives.get z.2)))) :
    Word Γ (fun i => Solvable.reply (x i).faithfulAction ((x i).joinedReply (solve i))) := by
  exact restoreList (fun i => (x i).faithfulAction) (fun i => (x i).nameRaw)
    (fun i => (x i).fixedGroup) (fun i => (x i).representatives) solve h.total ht hs

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
