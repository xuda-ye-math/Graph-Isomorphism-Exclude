module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Route
public import GIMachine.First.Quartic.TerminalLifts.Source
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Comparing a local image order to the subset count

The scan stops at the smaller of the visible cap and the subset
count. For a long fibre the budget proves that the change of cutoff
preserves the test. Whenever the scan succeeds, monotonicity of the
ordered search gives exactly the original list of lifts.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Clusters

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed
open Interpreter (Access Leaf)
open Subsets (Place Permit RunsAt)

namespace Fibre

variable (x : Fibre)

abbrev group := x.z.p.σ.stabilizer x.a
abbrev fixed := Fixed.Scope.stabilizer x.z.p.base x.z.p.σ x.a
abbrev action := (x.z.p.P.children x.a).action
abbrev order := x.z.order x.a
abbrev long := x.D.x.d < x.q
abbrev stop := min x.z.p.B (2^x.q)
abbrev scan := Tables.Image.list x.action x.fixed.base.gens x.stop
abbrev lifts := x.z.point.lifts x.z.p.S x.a
abbrev columns (l : List x.group) := l.map (x.fixed.base.action.prod x.action.toPerm)
abbrev limited := x.order ≤ 2^x.q

theorem limit (h : x.long) (e : x.limited) : x.order ≤ x.stop := by
  have he := x.z.budget x.a h
  rw [min_eq_left e] at he
  exact le_min he e

theorem room (h : x.long) (e : ¬ x.limited) : 2^x.q ≤ x.z.p.B := by
  have he := x.z.budget x.a h
  rwa [min_eq_right (le_of_not_ge e)] at he

theorem lifts_count : x.lifts.length = x.order :=
  (x.z.point.lifts_count x.z.p.S x.a).trans (x.z.point.order_exact x.z.p.S x.a).symm

theorem exact_scan (h : x.long) (e : x.limited) : x.scan = some x.lifts :=
  TerminalLifts.cap_eq x.action x.fixed.base.gens x.fixed.base.generated
    (x.lifts_count.le.trans (x.limit h e))

theorem full (l : List x.group) (e : x.scan = some l) : x.limited := by
  have h := Tables.Image.covers x.action x.fixed.base.gens x.fixed.base.generated e
  have v := Tables.Image.range_le x.action h.2
  exact (x.z.point.order_exact x.z.p.S x.a).le.trans
    (v.trans (h.1.trans (min_le_right _ _)))

theorem failed (h : x.long) : x.scan = none ↔ ¬ x.limited := by
  constructor
  · exact fun e f => (Option.some_ne_none _) ((x.exact_scan h f).symm.trans e)
  intro e
  cases t : x.scan with
  | none => rfl
  | some l => exact False.elim (e (x.full l t))

end Fibre

namespace Enabled

variable {α : Type} {Γ : Context α} {x : α → Fibre} (k : Enabled Γ x)

include k

theorem reduced :
    Scan.Batch Γ (fun i => (x i).columns (x i).fixed.base.gens) := by
  have he : Word Γ (fun i => (x i).raw.encode ++ []) :=
    k.raw.congr (fun _ => (List.append_nil _).symm)
  have red : ∀ i, Adjusted.Reduction (x i).raw.stabilizers
      ((x i).columns (x i).fixed.base.gens) :=
    fun i => Adjusted.of_scope (x i).fixed (x i).action
  exact Adjusted.reduced_word red (Adjusted.header_word he)

theorem search : Scan.Optional Γ (fun i => (x i).scan.map (x i).columns) := by
  have h := Scan.optional_result k.size k.arity (Cap.capped k.cap k.arity) k.reduced
  apply Word.congr h
  intro i
  exact congrArg (Tables.Packet.columnCodec (x i).D.x.s (x i).q).list.option.put
    (Scan.state_eq (x i).action (x i).fixed.base.action (x i).fixed.base.gens (x i).stop)

theorem overflow (h : ∀ i, (x i).long) : Num Γ (fun i => bit (¬ (x i).limited)) := by
  let w := fun i (l : Option (List (x i).group)) => (Tables.Packet.columnCodec (x i).D.x.s (x i).q).list.option.put
    (l.map (x i).columns)
  apply (emptyBit (z := fun i => (x i).scan) w k.search (fun _ => rfl)
    (fun _ _ => rfl)).congr
  exact fun i => congrArg bit (propext ((x i).failed (h i)))

theorem lifted (h : ∀ i, (x i).long) (e : ∀ i, (x i).limited) :
    Scan.Batch Γ (fun i => (x i).columns (x i).lifts) := by
  apply Word.congr k.search.batch
  intro i
  dsimp only
  rw [(x i).exact_scan (h i) (e i)]
  rfl

end Enabled

end GI.Quartic.TableRAM.Primitive.Labelled.Clusters

