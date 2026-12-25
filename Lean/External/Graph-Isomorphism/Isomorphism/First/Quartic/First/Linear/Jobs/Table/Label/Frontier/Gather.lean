module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Frontier.Place
public import GIMachine.First.Quartic.Terminal.Merge
public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Vector

@[expose] public section

/-!
# Merging a finite row of subproblems

All calls share one scope. The vector primitive gives the counted
ordered list of returned cosets, including failed trials. It is
merged and compressed in the numbering of the scope.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Subsets

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Terminal
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Label.Frontier

namespace Place

variable (p : Place) {m : ℕ} (call : Fin m → p.Cmd)

abbrev collect := p.S.gather call
abbrev results := List.ofFn (fun j => (call j).run p.x.f)

theorem collect_log : p.log (p.collect call) =
    (List.finRange m).flatMap (fun j => p.log (call j)) := by
  rw [log,collect,Fixed.Scope.gather,Query.requests,Query.requests_bind,Query.requests,
    Collect.requests,List.append_nil]

theorem collect_used (j : Fin m) (q : p.x.Request) (h : p.used (call j) q) :
    p.used (p.collect call) q := by
  change q ∈ p.log _
  rw [collect_log]
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,h⟩

theorem collect_output : (p.collect call).run p.x.f =
    shrink p.base (GeneratorCoset.merge (p.results call)) := by
  have e : (Collect.fill none call (List.finRange m)).run p.x.f =
      (fun j => (call j).run p.x.f) :=
    funext fun j => Collect.at_index _ _ _ _ (List.mem_finRange j)
  rw [collect,Fixed.Scope.gather,Query.run,Query.run_bind,Query.run,e]

theorem collect_stream :
    First.Listed.results p.base (p.results call) =
      Codec.nat.put p.x.s ++ (Codec.nat.put m ++ (List.finRange m).flatMap
        (fun j => p.out (call j))) := by
  change _ ++ First.Listed.Merge.stream _ _ = _
  rw [First.Listed.Merge.stream_eq,results,List.length_ofFn,List.ofFn_eq_map,List.flatMap_map]
  rfl

end Place

abbrev Permit {α : Type} (Γ : Context α) (p : α → Place) (q : ∀ i, (p i).Cmd) :=
  SessionPort.Plain Γ (fun i => (p i).x) (fun i => (p i).used (q i))

abbrev RunsAt {α : Type} (Γ : Context α) (p : α → Place) (q : ∀ i, (p i).Cmd) :=
  Plays Γ (fun i => (p i).visible (q i)) (fun i => (p i).out (q i))

variable {α : Type} {Γ : Context α} {p : α → Place} {m : α → ℕ}

theorem Data.gather (h : Data Γ p) (hm : Num Γ m) (call : ∀ i, Fin (m i) → (p i).Cmd)
    (live : Permit Γ p (fun i => (p i).collect (call i)))
    (step : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ i, Fin (m (e i)), Num Δ (fun i => (j i).val) →
        Permit Δ (fun i => p (e i)) (fun i => call (e i) (j i)) →
        RunsAt Δ (fun i => p (e i)) (fun i => call (e i) (j i))) :
    RunsAt Γ p (fun i => (p i).collect (call i)) := by
  let l := fun i j => (p i).visible (call i j)
  let y := fun i j => (p i).out (call i j)
  have batch : Batch.Cells Γ l y := by
    intro β Δ e r val j hj
    have inc : Inclusion Γ Δ e := ⟨r,val⟩
    exact step inc j hj ((live.weaken inc).restrict
      (fun i => (p (e i)).used (call (e i) (j i)))
      (fun i => (p (e i)).collect_used (call (e i)) (j i)))
  have merged := (Plays.vector hm batch).finish
    (v := fun i => (p i).out ((p i).collect (call i))) (by
      intro β e w
      have stream := (h.size.reindex e).put.append w
      have data : Word (Γ.reindex e) (fun i => First.Listed.results (p (e i)).base
          ((p (e i)).results (call (e i)))) :=
        stream.congr (fun i => ((p (e i)).collect_stream _).symm)
      apply (First.Quartic.Terminal.merge (fun i => (p i).base)
        (fun i => (p i).results (call i)) e data).congr
      intro i
      rw [Place.out,Place.collect_output]
      rfl)
  apply merged.congr _ (fun _ => rfl)
  intro i
  change _ = ((p i).log ((p i).collect (call i))).flatMap (p i).x.script
  rw [Place.collect_log,List.flatMap_assoc]

end GI.Quartic.TableRAM.Primitive.Labelled.Subsets

