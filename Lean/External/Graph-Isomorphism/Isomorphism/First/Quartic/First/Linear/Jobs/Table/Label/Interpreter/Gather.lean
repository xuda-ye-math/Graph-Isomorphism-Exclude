module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Grouping
public import GIMachine.First.Quartic.LabelCells.Unframe
public import GIMachine.First.Quartic.Terminal.Merge
public import GIReduce.Table.Label.Alternatives

@[expose] public section

/-!
# Returning from refinement

The replies are merged in the order of the target list, counting
all occurrences. No new request is made by this instruction.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

structure Gather (p : Problem) where
  I : Type
  jobs : List I
  call : I → p.x.Program (Answer p.H)

namespace Gather

variable {p : Problem} (z : Gather p)

def replies := frames (fun i => wire p ((z.call i).run p.x.f)) z.jobs
def input := pair (header p) z.replies
def task := Label.alternatives p.S z.jobs z.call
def action := Jump.done (wire p (z.task.run p.x.f))

def finish := rule (I := Gather) (fun _ => input) (fun _ => action) (fun _ _ => [])

theorem log :
    z.task.requests p.x.f = z.jobs.flatMap (fun j => (z.call j).requests p.x.f) := by
  rw [task,Label.alternatives,Fixed.Scope.gather,Query.requests,Query.requests_bind,Query.requests,
    Collect.requests,List.append_nil]
  have e := List.ofFn_getElem_eq_map z.jobs (fun j => (z.call j).requests p.x.f)
  rw [List.ofFn_eq_map] at e
  rw [List.flatMap_def,List.flatMap_def]
  exact congrArg List.flatten e

theorem output :
    z.task.run p.x.f = shrink p.base (GeneratorCoset.merge
      (z.jobs.map (fun j => (z.call j).run p.x.f))) := by
  let q := fun j => z.call (z.jobs.get j)
  have eq : (Collect.fill none q (List.finRange z.jobs.length)).run p.x.f =
      (fun j => (q j).run p.x.f) :=
    funext fun j => Collect.at_index _ _ _ _ (List.mem_finRange j)
  rw [task,Label.alternatives,Fixed.Scope.gather,Query.run,Query.run_bind,Query.run,eq]
  exact congrArg (fun zs => shrink p.base (GeneratorCoset.merge zs))
    (List.ofFn_getElem_eq_map z.jobs (fun j => (z.call j).run p.x.f))

theorem ready : Ready finish := by
  apply ready_rule
  intro α Γ p k _ f t _ h ht
  let zs := fun i => (f i).jobs.map (fun j => ((f i).call j).run (p i).x.f)
  have hf := (readPair h).2
  have hx : Word Γ (fun i => First.Listed.results (p i).base (zs i)) := by
    apply (k.size.put.append (First.Quartic.LabelCells.frames_join hf)).congr
    intro i
    dsimp only [zs]
    rw [First.Listed.results_eq,List.length_map,List.flatMap_map]
    rfl
  have merged := First.Quartic.Terminal.merge (fun i => (p i).base) zs id hx
  apply Plays.done
  apply Stack.resume_word _ ht
  apply merged.congr
  intro i
  rw [output]
  rfl

end Gather

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

