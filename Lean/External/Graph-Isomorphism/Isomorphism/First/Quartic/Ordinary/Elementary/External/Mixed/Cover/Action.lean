module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Enumerate
public import GIMachine.First.Affine.Chart.Seed.Stages
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Process.Finish

@[expose] public section

/-!
# Moving a position mask by the visible first permutation block
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open Formula Image GI.Position.Equalizer GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.Tables

open GI.Position.Batches Local

abbrev image (a : Task) := Ordered.outer a.N.A.action a.N.R.positionsDomain

theorem first (a : Task) (g : a.N.L) (j : Fin (board a).n) :
    (a.act g (Fin.castAdd a.S.b j)).val = (image a (a.N.η g) j).val :=
  congrArg Fin.val (EqualizerRAM.left a.N.R.positionsDomain a.N.R.domain a.S.v (a.N.η g) j)

theorem act_mem (a : Task) (I : Finset (board a).X) (g : a.N.L)
    (j : Fin (board a).n) :
    j ∈ (board a).image (a.N.seedAction.act I g) ↔
      image a (a.N.η g) j ∈ (board a).image I := by
  rw [Board.member,Board.member]
  exact (subsets_mem a.N.A.action I (a.N.η g) _).trans
    (by rw [show (board a).slot (image a (a.N.η g) j) = _ from
      Ordered.outer_apply a.N.A.action a.N.R.positionsDomain (a.N.η g) j])

variable {α : Type} {Γ : Context α} {a : α → Task}
    {I : ∀ i, Finset (board (a i)).X}
    (h : Shown Γ (fun i => board (a i)) I)

include h

theorem moved (g : ∀ i, (a i).N.L)
    (hg : Scan.Table Γ (fun i => (a i).act (g i))) :
    Shown Γ (fun i => board (a i)) (fun i => (a i).N.seedAction.act (I i) (g i)) := by
  let n := fun i => (board (a i)).n
  have sz : Num Γ n := Shown.size h
  apply Listed.Spread.encode sz
  apply SetWord.make sz
  have r := (hg.liftFin n).apply (j := fun z => Fin.castAdd (a z.1).S.b z.2) (Num.finIndex Γ n)
  have m := ((Shown.slots h).liftFin n).mem
    (fun z => image (a z.1) ((a z.1).N.η (g z.1)) z.2) (r.congr fun _ => first _ _ _)
  exact m.congr fun z => congrArg bit (propext (act_mem _ _ _ _).symm)

theorem sameImages : GI.RAM.First.Affine.Chart.Seed.Matches Γ
    (fun i => (a i).N.seedAction) I (fun i => (a i).act) := by
  intro β Δ e k he g j hg hj
  have hi : Shown Δ (fun b => board (a (e b))) (fun b => I (e b)) := h.pull e k he
  exact Shown.equal (moved (a := a ∘ e) hi g hg) (moved (a := a ∘ e) hi j hj)
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

