module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Selected
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Run

@[expose] public section

/-!
# Mask restrictions in the parent and child orderings
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open Formula Image GI.Position.Equalizer GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.Tables

variable {α : Type} {Γ : Context α} {A : α → Board} {I J : ∀ i, Finset (A i).X}

namespace Shown

theorem make (n : Num Γ (fun i => (A i).n))
    (h : Num (Γ.bindFin fun i => (A i).n) (fun z => bit ((A z.1).slot z.2 ∈ I z.1))) :
    Shown Γ A I := by
  apply Listed.Spread.encode n
  apply SetWord.make n
  exact h.congr fun _ => congrArg bit (propext (Board.member ..).symm)

variable (h : Shown Γ A I)
include h

theorem atSlot (j : ∀ i, Fin (A i).n) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit ((A i).slot (j i) ∈ I i)) :=
  ((slots h).mem j hj).congr fun _ => congrArg bit (propext (Board.member ..))

theorem diff (g : Shown Γ A J) : Shown Γ A (fun i => I i \ J i) := by
  apply Listed.Spread.encode (size h)
  apply Word.congr (SetWord.diff (size h) (slots h) (slots g))
  intro i
  apply congrArg roster
  ext j
  rw [Finset.mem_sdiff,Board.member,Board.member,Board.member,Finset.mem_sdiff]

theorem inside : Word Γ (fun i => Codec.nat.list.put
    (((A i).d.inside (I i)).map fun x => ((A i).rank x).val)) := by
  apply Word.congr (slots h)
  intro i
  rw [Board.inside,List.map_map]
  unfold roster
  apply congrArg Codec.nat.list.put
  symm
  exact List.map_congr_left fun x _ => congrArg Fin.val ((A i).rank.apply_symm_apply x)

end Shown

open Local

theorem listed_values (a : Task) (B : Finset (board a).X) :
    (a.N.R.listed B).map Subtype.val = (board a).d.inside B := by
  unfold GI.Position.Batches.Mixed.Presentation.listed
  rw [List.map_pmap]
  simp
  rfl

theorem listed {a : α → Task} {B : ∀ i, Finset (board (a i)).X}
    (h : Shown Γ (board ∘ a) B) :
    Word Γ (fun i => Codec.nat.list.put (((a i).N.R.listed (B i)).map
      fun x => ((board (a i)).rank x.val).val)) := by
  apply (Shown.inside h).congr
  intro i
  have e := congrArg (fun l => l.map fun x => ((board (a i)).rank x).val)
    (listed_values (a i) (B i)).symm
  dsimp only at e
  rw [List.map_map] at e
  exact congrArg Codec.nat.list.put e

theorem retained {a : α → Task} (j : ∀ i, (a i).Index)
    (h : Shown Γ (board ∘ a) (fun i => (a i).N.A.kept ((a i).C.p.atRow (j i)))) :
    Word Γ (fun i => EqualizerRAM.Child.retained (a i).N.R (a i).C.p (j i)) :=
  listed (a := a) h

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

