module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Recover
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.GridOps

@[expose] public section

/-!
# Building the next quotient table

The old packet contains all data needed for the quotient action
and for deciding which parent pairs are reachable. The separate
reply array is accessed only for reachable pairs.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open GI.Vector.Homogeneous.Terminal
open Labelled.Subsets (Place Permit RunsAt)

variable {α : Type} {Γ : Context α}

namespace StageView

variable {x : α → Stage} (h : StageView Γ x)
    (D : ∀ i, (x i).z.At (x i).U)
    (hw : Word Γ (fun i => (x i).replies (D i)))

include h hw

theorem parent_entry {b e : ∀ i, Fin (x i).job.p.count}
    (hb : Num Γ (fun i => (b i).val)) (he : Num Γ (fun i => (e i).val)) :
    Word Γ (fun i => (x i).Work.wire ((x i).parents (D i) (b i) (e i))) := by
  let q := fun i => (x i).align (b i) (e i)
  apply cases_word (h.missed (b := b) (e := e) hb he)
  · apply (Word.const _ [false]).congr
    intro i
    rw [(x i.val).missing _ _ _ i.property]
    rfl
  · let f := @Subtype.val α (fun i => q i ≠ none)
    let t : ∀ i, GeneratorCoset (x (f i)).job.H := fun i => (q i.val).get (Option.isSome_iff_ne_none.mpr i.property)
    have v := h.weaken (e := f) (Δ := Γ.reindex f) ⟨id,fun _ _ => rfl⟩
    exact v.recovered (b := fun i => b (f i)) (e := fun i => e (f i)) (t := t) (hb.reindex f) (he.reindex f)
      (fun i => D (f i)) (hw.reindex f)
      (fun i => (Option.some_get (Option.isSome_iff_ne_none.mpr i.property)).symm)

theorem parent_grid : Word Γ (fun i => ((x i).parent (D i)).grid) := by
  apply Labelled.Clusters.grid_word (p := fun i => (x i).Work) h.m
    (fun i => (x i).parents (D i))
  intro β Δ f inc b e hb he
  exact (h.weaken inc).parent_entry (fun i => D (f i)) (hw.weaken inc) (b := b) (e := e) hb he

theorem parent : Word Γ (fun i => ((x i).parent (D i)).packet.encode) :=
  h.home.size.put.append (h.m.put.append (Word.append h.lifted.parentColumns (h.parent_grid D hw)))

end StageView

end GI.Quartic.TableRAM.Lifted.Cover


