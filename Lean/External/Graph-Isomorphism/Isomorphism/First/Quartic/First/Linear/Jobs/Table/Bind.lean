module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Ordered

@[expose] public section

/-!
# Composing the physical table calls

Continuation requests are selected using the preceding answer. The
physical script is their ordered concatenation even when the continuation
changes the next request in response to the previous value.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.ShortRead GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Session

variable (x : Session) (p : x.Plan) (k : x.Value → x.Plan)

theorem continued :
    x.visible (p.bind k) = x.visible p ++ x.visible (k (p.run x.f)) := by
  rw [visible,Query.requests_bind,List.flatMap_append]

theorem returned : x.result (p.bind k) = x.result (k (p.run x.f)) := by
  rw [result,Query.run_bind]

end Session

variable {α : Type} {Γ : Context α} {x : α → Session}
    {p : ∀ i, (x i).Plan} {k : ∀ i, (x i).Value → (x i).Plan}

theorem Ready.first (h : Ready Γ x (fun i => (p i).bind (k i))) : Ready Γ x p := by
  apply h.restrict (fun i => (x i).used (p i))
  intro i q hq
  dsimp only [Session.used]
  rw [Query.requests_bind]
  exact List.mem_append_left _ hq

theorem Ready.next (h : Ready Γ x (fun i => (p i).bind (k i))) :
    Ready Γ x (fun i => k i ((p i).run (x i).f)) := by
  apply h.restrict (fun i => (x i).used (k i ((p i).run (x i).f)))
  intro i q hq
  dsimp only [Session.used]
  rw [Query.requests_bind]
  exact List.mem_append_right _ hq

theorem Executes.bind (run : Executes Γ x p)
    (next : ∀ {β : Type} (e : β → α),
      Word (Γ.reindex e) (fun i => (x (e i)).result (p (e i))) →
      Executes (Γ.reindex e) (fun i => x (e i))
        (fun i => k (e i) ((p (e i)).run (x (e i)).f))) :
    Executes Γ x (fun i => (p i).bind (k i)) := by
  have joined := Plays.bind
    (r := fun i => (x i).visible (k i ((p i).run (x i).f)))
    (v := fun i => (x i).result (k i ((p i).run (x i).f))) run next
  exact Plays.congr joined (fun i => ((x i).continued _ _).symm)
    (fun i => ((x i).returned _ _).symm)

theorem Base.start (base : Base Γ x) :
    Word Γ (fun i => (x i).reply (Orbit.start (x i).R)) := by
  apply shrinkWord (fun i => (x i).R) (fun i => some (Tables.Input.whole (x i).R))
    base.degree
  apply ((Word.bit Γ true).append (Word.append base.gens (Scan.Table.identity base.degree))).congr
  intro i
  simp only [Pullback.reply,Tables.Input.whole,Option.map_some,GeneratorCoset.project,map_one]
  rfl

end GI.Quartic.TableRAM
