module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Ground

@[expose] public section

/-!
# Conjoining a vector of answers

All repeated calls are retained. The same tape supplies the final
intersection and every individual script, in the order given by
the query. The empty family is accepted by the same code.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open Labelled.Subsets.Scoped (impose)
open GI.RAM.First.Listed.Merge (stream stream_eq)

namespace Together

variable (p : Place) {m : ℕ} (call : Fin m → p.Cmd)

def fill := Collect.fill none call (List.finRange m)
def all : p.Cmd := (fill p call).bind fun a => impose p (List.ofFn a)
abbrev last := impose p (p.results call)

theorem filled : (fill p call).run p.x.f = fun i => (call i).run p.x.f :=
  funext fun j => Collect.at_index _ _ _ _ (List.mem_finRange j)

theorem log : p.log (all p call) = (List.finRange m).flatMap
    (fun i => p.log (call i)) ++ p.log (last p call) := by
  rw [Place.log,all,Query.requests_bind,filled,fill,Collect.requests]

theorem output : p.out (all p call) = p.out (last p call) := by
  rw [Place.out,all,Query.run_bind,filled]

theorem inside (j : Fin m) (q : p.x.Request) (h : p.used (call j) q) : p.used (all p call) q := by
  change q ∈ p.log _
  rw [log]
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,h⟩)

theorem closing (q : p.x.Request) (h : p.used (last p call) q) : p.used (all p call) q := by
  change q ∈ p.log _
  rw [log]
  exact List.mem_append_right _ h

theorem packed : Batch.packed (fun i => p.out (call i)) = stream p.base (p.results call) := by
  rw [stream_eq,Place.results,List.length_ofFn,List.ofFn_eq_map,List.flatMap_map]
  rfl

end Together

open Together

variable {α : Type} {Γ : Context α} {z : α → Place} {n : α → ℕ}

theorem together (k : Labelled.Subsets.Data Γ z) (hn : Num Γ n)
    (call : ∀ i, Fin (n i) → (z i).Cmd)
    (live : Permit Γ z (fun i => Together.all (z i) (call i)))
    (step : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (n (e i)), Num Δ (fun i => (j i).val) →
        Permit Δ (fun i => z (e i)) (fun i => call (e i) (j i)) →
        RunsAt Δ (fun i => z (e i)) (fun i => call (e i) (j i))) :
    RunsAt Γ z (fun i => Together.all (z i) (call i)) := by
  let l := fun i j => (z i).visible (call i j)
  let y := fun i j => (z i).out (call i j)
  have batch : Batch.Cells Γ l y := by
    intro β Δ e r val j hj
    have inc : Inclusion Γ Δ e := ⟨r,val⟩
    exact step inc j hj ((live.weaken inc).restrict
      (fun i => (z (e i)).used (call (e i) (j i)))
      (fun i => inside (z (e i)) (call (e i)) (j i)))
  have close := live.restrict (fun i => (z i).used (last (z i) (call i)))
    (fun i => closing (z i) (call i))
  have both := (Plays.vector hn batch).bind
    (r := fun i => (z i).visible (last (z i) (call i)))
    (v := fun i => (z i).out (last (z i) (call i))) (by
      intro β e w
      exact (k.weaken (e := e) (Δ := Γ.reindex e) ⟨id,fun _ _ => rfl⟩).impose
        (fun i => (z (e i)).results (call (e i))) (close.reindex e)
        (w.congr (fun i => packed (z (e i)) _)))
  apply both.congr _ (fun i => (Together.output (z i) (call i)).symm)
  intro i
  change _ = ((z i).log (Together.all (z i) (call i))).flatMap (z i).x.script
  rw [Together.log,List.flatMap_append,List.flatMap_assoc]


end GI.Quartic.TableRAM.Primitive.Abelian

