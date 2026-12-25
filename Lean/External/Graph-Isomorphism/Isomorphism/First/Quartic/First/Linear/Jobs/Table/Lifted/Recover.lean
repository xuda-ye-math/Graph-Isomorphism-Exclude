module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Slots

@[expose] public section

/-!
# Recovering a parent entry from its trial replies

The order of the transporter representatives is computed again
from the unchanged row packet. The representative fixes the shift
for every trial. Only after all shifts are applied is the result
merged and compressed in the scope.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open GI.Vector.Homogeneous.Terminal
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LowerOps (answer answers flat)

variable {α : Type} {Γ : Context α}

theorem Stage.raw_word (x : Stage) (D : x.z.At x.U) (s : x.Slot) :
    x.reply D s = answer x.job (x.raw D s) := rfl

theorem Stage.stream_eq (x : Stage) (call : x.Index → x.Cmd) :
    Codec.nat.put x.L.reps.length ++ (List.finRange x.L.reps.length).flatMap
      (fun i => answer x.job ((call i).run x.z.f)) = answers x.job (x.Work.results call) := by
  change _ = First.Listed.Merge.stream x.z.base (x.Work.results call)
  erw [First.Listed.Merge.stream_eq,Place.results,List.length_ofFn,List.ofFn_eq_map,List.flatMap_map]
  rfl

namespace StageView

variable {x : α → Stage} (h : StageView Γ x)
    {b e : ∀ i, Fin (x i).job.p.count}
    (hb : Num Γ (fun i => (b i).val)) (he : Num Γ (fun i => (e i).val))

include h hb he

theorem missed : Num Γ (fun i => bit ((x i).align (b i) (e i) = none)) := by
  have visible := h.lifted.align (a := b) (b := e) hb he
  apply (visible.iteTop (Word.const _ []) (Word.bit _ true)).length.congr
  intro i
  change _ = bit (transporter (x i).job.S.base (x i).job.p.action (b i) (e i) = none)
  cases transporter (x i).job.S.base (x i).job.p.action (b i) (e i) with
  | none => exact (bit_true rfl).symm
  | some t => exact (bit_false (by simp)).symm

variable (D : ∀ i, (x i).z.At (x i).U)
    (hw : Word Γ (fun i => (x i).replies (D i)))
    {t : ∀ i, GeneratorCoset (x i).job.H}
    (ht : ∀ i, (x i).align (b i) (e i) = some (t i))

include hw

theorem read {j : ∀ i, (x i).job.L.Index} (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => answer (x i).job ((x i).raw (D i) ((b i,e i),j i))) := by
  have w := Abelian.Triples.entry (w := fun i => (x i).reply (D i)) h.m h.reps b e j hb he hj hw
  exact w.congr (fun i => (x i).raw_word (D i) ((b i,e i),j i))

include ht

omit hw in
theorem rep : Scan.Table Γ (fun i => (x i).job.v (t i).rep) :=
  h.lifted.alignRep (a := b) (b := e) (t := t) hb he ht

theorem translated {j : ∀ i, (x i).job.L.Index} (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => answer (x i).job
      (shift (OrbitLayer.target (x i).job.L (t i).rep (j i)) ((x i).raw (D i) ((b i,e i),j i)))) := by
  have align := h.rep (b := b) (e := e) (t := t) hb he ht
  have target := h.lifted.target (u := fun i => (t i).rep) (j := j) align hj
  exact h.lifted.shift (u := fun i => OrbitLayer.target (x i).job.L (t i).rep (j i))
    (c := fun i => (x i).raw (D i) ((b i,e i),j i)) target
    (h.read (b := b) (e := e) (j := j) hb he D hw hj)

theorem shifted {j : ∀ i, (x i).job.L.Index} (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => answer (x i).job (((x i).trial (D i) (b i) (t i).rep (j i)).run (x i).z.f)) := by
  have v := h.translated (b := b) (e := e) (t := t) (j := j) hb he D hw ht hj
  exact v.congr (fun i => congrArg (answer (x i).job)
    ((x i).shifted (D i) (b i) (e i) (t i) (ht i) (j i)))

theorem stream :
    Word Γ (fun i => answers (x i).job
      ((x i).Work.results ((x i).trial (D i) (b i) (t i).rep))) := by
  let n := fun i => (x i).L.reps.length
  let f := fun i j => answer (x i).job (((x i).trial (D i) (b i) (t i).rep j).run (x i).z.f)
  have v := h.weaken (e := Sigma.fst) (Δ := Γ.bindFin n) ⟨some,fun _ _ => rfl⟩
  have cell := v.shifted (b := fun p => b p.1) (e := fun p => e p.1)
    (t := fun p => t p.1) (j := Sigma.snd) (hb.liftFin n) (he.liftFin n)
    (fun p => D p.1) (hw.liftFin n) (fun p => ht p.1) (Num.finIndex Γ n)
  apply (h.reps.put.append (flat h.reps f cell)).congr
  intro i
  exact (x i).stream_eq ((x i).trial (D i) (b i) (t i).rep)

theorem recovered :
    Word Γ (fun i => (x i).Work.wire ((x i).parents (D i) (b i) (e i))) := by
  have y := h.lifted.gather
    (l := fun i => (x i).Work.results ((x i).trial (D i) (b i) (t i).rep))
    (h.stream (b := b) (e := e) (t := t) hb he D hw ht)
  exact y.congr (fun i => congrArg (answer (x i).job)
    ((x i).present (D i) (b i) (e i) (t i) (ht i)).symm)

end StageView

end GI.Quartic.TableRAM.Lifted.Cover


