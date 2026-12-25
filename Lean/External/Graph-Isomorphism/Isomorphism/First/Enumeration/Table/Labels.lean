module

public import Isomorphism.First.Enumeration.Table.Primitive
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Program

@[expose] public section

/-!
# Running the labelled branch on the original section

Only the smaller cutoff enters the test that separates the sparse
factor from the alternating letter action. The labelled solver and the
request port retain the same coordinates as the ordered reduction.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Tables GI.Tables.Fixed
open GI.Graph.FirstPlans.Frame.Layers (packet)
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian (sectionData)

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α} {z : α → Scene r a}

theorem EnumerationVisible.sectionData (v : EnumerationVisible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U) :
    First.Direct.Given Γ (fun i => (z i).joint (h i)) := by
  have data := Restrict.columns_word
    (t := fun i => packet (z i).base (z i).act (z i).grid) v.adjusted
  refine ⟨v.size,v.rows,data,?_,?_,fun i => (z i).single (h i)⟩
  · apply (Factor.generators_word v.size v.rows data v.gens).congr
    exact fun i => congrArg (Tables.Packet.columnCodec (z i).s (z i).degree).list.put
      (Factor.generators_eq (z i).task.projection (z i).factor.gens).symm
  · apply (Factor.generators_word v.size v.rows data
      (Image.PermList.empty (fun i => (z i).degree))).congr
    exact fun i => congrArg (Tables.Packet.columnCodec (z i).s (z i).degree).list.put
      (Factor.generators_eq (z i).task.projection []).symm

end GI.Quartic.TableRAM.Primitive

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Direct GI.RAM.First.Direct.Coordinate
open GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Joint
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian (labels)

variable {α : Type} {Γ : Context α} {r : Rates} {a : ℕ} {z : α → Scene r a}

namespace EnumerationVisible

variable (v : EnumerationVisible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U)

include v

theorem small : Num Γ (fun i => Image.bit ((z i).Small (h i))) :=
  Coordinate.test a (v.sectionData h) (selected (v.sectionData h))
    (v.toEnumerationHeader.price (fun i => (z i).hd))

theorem numbered (hs : ∀ i, (z i).Small (h i)) :
    Word Γ (fun i => (z i).report (h i)) := by
  have g := v.sectionData h
  have t := selected g
  have ho := Coordinate.order g t (v.toEnumerationHeader.price (fun i => (z i).hd)) hs
  apply Word.congr (sparseWire g t ho (fun i => (z i).cap (h i) (hs i)))
  intro i
  rw [Scene.report,Scene.numbered_eq _ _ (hs i)]
  rfl

end EnumerationVisible
end GI.Quartic.TableRAM.Primitive

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Direct GI.RAM.First.Direct.Coordinate
open GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Joint

open GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian (labels proofWide)

variable {α : Type} {Γ : Context α} {r : Rates} {a : ℕ} {z : α → Scene r a}

namespace EnumerationVisible

variable (v : EnumerationVisible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U)

include v

theorem letters (hl : ∀ i, ¬ (z i).Small (h i)) :
    Word Γ (fun i => (z i).report (h i)) := by
  have g := v.sectionData h
  apply Word.congr (Recognition.letterWire (fun i => (z i).joint (h i))
    (fun i => (z i).seed (h i)) (fun i => (z i).hd) (fun i => (z i).aut.order)
    hl (fun i => proofWide (z i).y (z i).factor (h i)) g (selected g) v.degree)
  intro i
  rw [Scene.report,Scene.letters_eq _ _ (hl i)]
  rfl

theorem report : Word Γ (fun i => (z i).report (h i)) := by
  apply Image.cases_word (v.small h)
  · let e := @Subtype.val α (fun i => (z i).Small (h i))
    exact (v.reindex e).numbered (fun i => h (e i)) Subtype.property
  · let e := @Subtype.val α (fun i => ¬ (z i).Small (h i))
    exact (v.reindex e).letters (fun i => h (e i)) Subtype.property

end EnumerationVisible
end GI.Quartic.TableRAM.Primitive

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Tables.Fixed.Joint GI.RAM.First.Direct.Coordinate
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian (modeCode)

variable {α : Type} {Γ : Context α}
variable {r : Rates} {a : ℕ} {z : α → Scene r a}

theorem EnumerationVisible.parsed (v : EnumerationVisible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U) :
    Parsed Γ (fun i => (z i).joint (h i)) (fun i => (z i).chosen (h i)) :=
  parse (v.report h)

end GI.Quartic.TableRAM.Primitive

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

open SessionPort

variable {α : Type} {Γ : Context α} {r : Rates} {a : ℕ} {z : α → Scene r a}

theorem EnumerationVisible.port (v : EnumerationVisible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U)
    (live : Live Γ z (fun i => (z i).direct (h i))) :
    Plain Γ (fun i => (z i).inner (h i)) (fun i =>
      ((z i).inner (h i)).used ((z i).localTask (h i))) :=
  SessionPort.relay (c := fun i => (z i).corridor (h i))
    (fun i => (z i).localTask (h i)) (middleRoute h live)
    (v.parsed h).points (v.parsed h).auxiliary

end GI.Quartic.TableRAM.Primitive

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α : Type} {Γ : Context α} {r : Rates} {a : ℕ} {z : α → Scene r a}

theorem EnumerationVisible.link (v : EnumerationVisible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U) :
    Preimage.Known Γ (fun i => (z i).link (h i)) :=
  ⟨v.size,(v.parsed h).points,(v.parsed h).cols⟩

end GI.Quartic.TableRAM.Primitive

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Graph.FirstPlans.Frame.Layers (packet)

variable {α : Type} {Γ : Context α} {r : Rates} {a : ℕ} {z : α → Scene r a}

namespace EnumerationVisible

variable (v : EnumerationVisible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U)

include v

theorem jointRows : Num Γ (fun i => ((z i).joint (h i)).degree) :=
  v.rows.congr fun i => (First.Direct.degree (z i).y (z i).factor (h i)).symm

theorem parentCell (u w : ∀ i, Fin ((z i).joint (h i)).degree)
    (hu : Num Γ (fun i => (u i).val)) (hw : Num Γ (fun i => (w i).val)) :
    Word Γ (fun i => Pullback.reply ((z i).parent (h i)).base.action
      ((z i).cells (h i) (u i) (w i))) := by
  let y := fun i => (z i).alignment (h i)
  have cell := Restrict.select_word
    (t := fun i => packet (z i).base (z i).act (z i).grid) v.adjusted
    (u := fun i => (y i).row (u i)) (v := fun i => (y i).row (w i))
    (hu.congr fun i => ((z i).row (h i) (u i)).symm)
    (hw.congr fun i => ((z i).row (h i) (w i)).symm)
  exact cell.congr fun i => ((z i).cell (h i) (u i) (w i)).symm

theorem jointCell (u w : ∀ i, Fin ((z i).joint (h i)).degree)
    (hu : Num Γ (fun i => (u i).val)) (hw : Num Γ (fun i => (w i).val)) :
    Word Γ (fun i => Pullback.reply ((z i).project (h i)).base.action
      ((z i).matrix (h i) (u i) (w i))) := by
  let _ : ∀ i, Group ((z i).link (h i)).J := fun i => ((z i).link (h i)).J.toGroup
  exact (v.link h).seen.pull (fun i => (z i).cells (h i) (u i) (w i)) (v.parentCell h u w hu hw)

theorem jointAction (g : ∀ i, ((z i).link (h i)).J)
    (hg : Scan.Table Γ (fun i => ((z i).project (h i)).base.action (g i))) :
    Scan.Table Γ (fun i => ((z i).motion (h i)).toPerm (g i)) := by
  let _ : ∀ i, Group ((z i).link (h i)).J := fun i => ((z i).link (h i)).J.toGroup
  exact childAction (v.sectionData h) (fun i => ((z i).project (h i)).project (g i))
    ((v.link h).seen.project g hg)

theorem finish (ans : Word Γ (fun i => (z i).localReply (h i))) :
    Word Γ (fun i => (z i).response ((z i).direct (h i))) := by
  let _ : ∀ i, Group ((z i).link (h i)).J := fun i => ((z i).link (h i)).J.toGroup
  have sent := (v.link h).seen.descend (fun i => (z i).innerResult (h i)) ans
  let b := fun i => ((z i).project (h i)).descend ((z i).innerResult (h i))
  let b' := fun i => ((z i).alignment (h i)).restore (z i).y.scope (b i)
  have full : Word Γ (fun i => Pullback.reply (z i).base.action (b' i)) :=
    sent.congr fun i => ((z i).restored_reply (h i) (b i)).symm
  exact (shrinkWord (fun i => (z i).base) b' v.size full).congr fun i =>
    congrArg (Pullback.reply (z i).base.action) ((z i).direct_output (h i)).symm

end EnumerationVisible
end GI.Quartic.TableRAM.Primitive

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

namespace EnumerationVisible

variable {α : Type} {Γ : Context α} {r : Rates} {a : ℕ} {z : α → Scene r a}
    (v : EnumerationVisible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U)

include v

theorem cap : Num Γ (fun i => (z i).bound) := by
  let price := (Joint.OrderLocator.finalRates r a).localPrice.work
  exact (Cap.fixed_power (v.toEnumerationHeader.price (fun i => (z i).hd)) price.param).mul
    (Cap.fixed_power ((Num.const Γ 16).add v.input.length) price.size)

theorem motion :
    Scan.Batch Γ (fun i => ((z i).project (h i)).base.gens.map
      (((z i).project (h i)).base.action.prod ((z i).motion (h i)).toPerm)) := by
  apply (v.link h).motion (v.jointRows h) (fun i => (z i).motion (h i))
  intro β Δ e inc g hg
  exact (v.weaken inc).jointAction (fun i => h (e i)) g hg

theorem framed : Labelled.Known Γ (fun i => (z i).problem (h i)) := by
  have data := v.parsed h
  refine ⟨v.degree,v.size.add data.points,data.points,data.clusters,v.jointRows h,
    Num.const Γ 0,data.mode.congr (fun i => ((z i).mode (h i)).symm),
    (Num.const Γ 0).congr (fun i => ((z i).no_mixed (h i)).symm),
    v.cap,data.parent,data.mask,(v.link h).pointAction,v.motion h,?_⟩
  intro β Δ e inc j k hj hk
  exact (v.weaken inc).jointCell (fun i => h (e i)) j k hj hk

end EnumerationVisible
end GI.Quartic.TableRAM.Primitive

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

variable {r : Rates} {a : ℕ}

theorem enumerationAccess {α : Type} {Γ : Context α} {z : α → Scene r a}
    (v : EnumerationVisible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U)
    (live : Primitive.Live Γ z (fun i => (z i).direct (h i))) :
    Access Γ (fun i => (z i).problem (h i)) := by
  have parsed := v.parsed h
  have inner : Base Γ (fun i => (z i).inner (h i)) :=
    ⟨live.degree.add parsed.points,productBase (x := fun i => (z i).x)
      (fun i => ((z i).corridor (h i)).Z)
      live.toBase parsed.points parsed.auxiliary⟩
  exact ⟨v.framed h,inner.start⟩

theorem enumerationDirect : EnumerationDirectRuns r a := by
  intro α Γ z v h live
  let p := fun i => (z i).problem (h i)
  have inner := Clusters.solver p (enumerationAccess v h live) (v.port h live)
  have restore := Plays.finish inner
    (v := fun i => (z i).response ((z i).direct (h i)))
    (fun e ans => (v.reindex e).finish (fun i => h (e i)) ans)
  exact restore.congr (fun i => ((z i).direct_visible (h i)).symm) (fun _ => rfl)

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter
