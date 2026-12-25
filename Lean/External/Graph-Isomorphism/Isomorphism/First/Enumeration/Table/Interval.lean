module

public import Isomorphism.First.Enumeration.Table.Abelian

@[expose] public section

/-!
# Lower chief factors in the supplied numbering

The endpoints come from the computed profile. Each lifted trial carries
the same generator columns, and its reply is decoded using the ordered
representatives in that trial.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.ChiefStep

variable {r : Rates} {a : ℕ}

variable {α β : Type} {Γ : Context α} {x : α → Stage r a}

structure EnumerationStageView (Γ : Context α) (x : α → Stage r a) : Prop
    extends EnumerationSeen Γ (fun i => (x i).toBoard) where
  low : PermList Γ (fun i => Affine.visible (x i).B)
  high : PermList Γ (fun i => Affine.visible (x i).U)

theorem EnumerationStageView.weaken (h : EnumerationStageView Γ x) {Δ : Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : EnumerationStageView Δ (x ∘ e) :=
  ⟨h.toEnumerationSeen.weaken inc,Word.pull h.low e inc.port inc.value,Word.pull h.high e inc.port inc.value⟩

end GI.Quartic.TableRAM.Primitive.Abelian

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic (LowerOps.Data)

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α}

theorem EnumerationReady.projection {z : α → Ground r a} (h : EnumerationReady Γ z) :
    Scan.Batch Γ (fun i => (z i).D.base.gens.map (First.Factor.visible (z i).D)) := by
  let s := fun i => (z i).base.gens
  let g := fun i t => ((z i).D.project t).val
  have hp : PermList Γ (fun i => (s i).map (g i)) := by
    apply Word.congr h.raw
    intro i
    exact congrArg (Codec.permutation _).list.put List.map_map
  apply Word.congr (First.Direct.Extension.paired s (fun i => (z i).base.action) g
    h.home.size h.data.size h.home.gens hp)
  intro i
  dsimp only [First.Factor.visible]
  rw [(z i).same,(z i).target]
  rfl

theorem EnumerationSeen.lifted {b : α → Board r a} (h : EnumerationSeen Γ b)
    (V : ∀ i, Node (b i).z.y.x) (v : PermList Γ (fun i => Affine.visible (V i))) :
    Scan.Batch Γ (fun i => ((b i).z.D.generators (V i).gens).map
      ((b i).z.base.action.prod (b i).τ.toPerm)) := by
  let D := fun i => (b i).z.D
  have col : Scan.Batch Γ (fun i => (D i).base.gens.map
      ((D i).base.action.prod (b i).τ.toPerm)) := by
    apply Word.congr h.columns
    intro i
    dsimp only [D]
    rw [(b i).z.same]
    rfl
  have names : PermList Γ (fun i => (V i).gens.map (D i).target) := by
    apply Word.congr v
    intro i
    dsimp only [D]
    rw [(b i).z.target]
    rfl
  have op := First.Joint.Lift.generators_word D (fun i => (b i).τ)
    (fun i => (V i).gens) h.home.size h.data.size h.n h.toEnumerationReady.projection col names
  apply Word.congr op
  intro i
  dsimp only [D]
  rw [(b i).z.same]

namespace EnumerationStageView

variable {x : α → Stage r a} (h : EnumerationStageView Γ x)

include h

theorem lifted : First.Quartic.LowerOps.Data Γ (fun i => (x i).job) := by
  refine ⟨⟨h.home.size,h.n,Cap.fixed_power h.data.size 14,?_,?_,h.toEnumerationSeen.columns⟩,h.grid⟩
  · exact h.toEnumerationSeen.lifted (fun i => (x i).B) h.low
  · exact h.toEnumerationSeen.lifted (fun i => (x i).U) h.high

theorem m : Num Γ (fun i => (x i).m) := h.lifted.parents
theorem reps : Num Γ (fun i => (x i).L.reps.length) := h.lifted.count

end EnumerationStageView

end GI.Quartic.TableRAM.Primitive.Abelian

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α}
    {x : α → Stage r a}

namespace EnumerationStageView

variable (h : EnumerationStageView Γ x) {b : ∀ i, Fin (x i).job.p.count} {u : ∀ i, (x i).job.H}
    {j : ∀ i, (x i).job.L.Index}

include h

theorem grid_program (hb : Num Γ (fun i => (b i).val))
    (hu : Scan.Table Γ (fun i => (x i).job.v (u i)))
    (hj : Num Γ (fun i => (j i).val))
    (live : SessionPort.Plain Γ (fun i => (x i).Work.x)
      (fun i => (x i).Work.used ((x i).impose (b i) (u i) (j i)))) :
    Plays Γ (fun i => (x i).Work.visible ((x i).impose (b i) (u i) (j i)))
      (fun i => ((x i).sub (b i) (u i) (j i)).grid) := by
  have ht := h.lifted.target (j := j) (u := u) hu hj
  apply Labelled.Clusters.matrix_program (p := fun i => (x i).Work) h.reps
    (fun i => (x i).inner (b i) (u i) (j i)) live
  intro β Δ e inc l k hl hk permit
  have v := h.weaken inc
  have w := v.lifted.constraints (a := fun i => b (e i))
    (u := fun i => (x (e i)).target (u (e i)) (j (e i)))
    (i := l) (j := k) (hb.pull e inc.port inc.value) (ht.pull e inc.port inc.value) hl hk
  exact v.toEnumerationReady.wide.impose
    (fun i => (x (e i)).terms (b (e i)) (u (e i)) (j (e i)) (l i) (k i)) permit w

theorem prepare (hb : Num Γ (fun i => (b i).val))
    (hu : Scan.Table Γ (fun i => (x i).job.v (u i)))
    (hj : Num Γ (fun i => (j i).val))
    (live : SessionPort.Plain Γ (fun i => (x i).Work.x)
      (fun i => (x i).Work.used ((x i).impose (b i) (u i) (j i)))) :
    Plays Γ (fun i => (x i).Work.visible ((x i).impose (b i) (u i) (j i)))
      (fun i => ((x i).sub (b i) (u i) (j i)).packet.encode) := by
  apply (h.grid_program (b := b) (u := u) (j := j) hb hu hj live).finish
  intro β e grid
  exact (h.home.size.reindex e).put.append ((h.reps.reindex e).put.append
    (Word.append (Word.reindex h.lifted.conjColumns e) grid))

end EnumerationStageView

end GI.Quartic.TableRAM.Primitive.Abelian

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LowerOps (answer answers flat)

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α}

namespace EnumerationStageView

variable {x : α → Stage r a} (h : EnumerationStageView Γ x)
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
  have w := Triples.entry (w := fun i => (x i).reply (D i)) h.m h.reps b e j hb he hj hw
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

end EnumerationStageView

end GI.Quartic.TableRAM.Primitive.Abelian

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α}

namespace EnumerationStageView

variable {x : α → Stage r a} (h : EnumerationStageView Γ x)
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

end EnumerationStageView

end GI.Quartic.TableRAM.Primitive.Abelian
