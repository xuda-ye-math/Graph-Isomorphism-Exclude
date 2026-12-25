module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Plain
public import Isomorphism.First.Caller.Direct.Relay

@[expose] public section

/-!
# The physical route through a joint labelling

The relay inserts the labelled action in the auxiliary packet. The
two numbered cosets are preserved, since the spare zero-degree
factor in the inner request is forgotten. Restoring an answer keeps
all of its generators by the compactness part of the reply contract.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

namespace SessionPort

structure Corridor where
  outer : Session
  Z : LocalBase outer.d
  u : Tables.Input (outer.G × Z.group)
  fits : Joint.Fits outer.R Z outer.r outer.t

namespace Corridor

variable (c : Corridor)

abbrev send := Joint.forward c.outer.R c.Z c.outer.r c.outer.t c.u c.fits
abbrev changed := Joint.induced c.outer.R c.Z c.outer.r c.outer.t c.u c.fits c.outer.f
abbrev inner : Session := ⟨c.outer.d,c.outer.s+c.Z.degree,c.outer.G × c.Z.group,
  addAuxiliary c.outer.R c.Z,c.u,Joint.internal c.outer.r,c.changed,c.outer.script ∘ c.send⟩
abbrev lift {A : Type} (p : c.inner.Program A) :=
  Joint.relay c.outer.R c.Z c.outer.r c.outer.t c.u c.fits p

theorem response (w : WreathRequest c.inner.d c.inner.G)
    (h : (c.send (tag c.inner w)).val.Good c.outer.s (c.outer.f (c.send (tag c.inner w)))) :
    c.outer.response (c.send (tag c.inner w)) = c.inner.response (tag c.inner w) :=
  (Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian.relay_response
    c.outer.R c.Z w.overBase rfl _ h).symm

theorem coset (w : WreathRequest c.inner.d c.inner.G) (z : GeneratorCoset w.Source) :
    Pullback.coset (Blocks.number c.inner.R w.q) z =
      Pullback.coset ((Joint.question c.Z w.overBase).problem.group
        (addAuxiliary c.outer.R c.Z)).action
          ((z.project w.includeBase).project (Joint.drop c.Z w.overBase)) := by
  erw [Pullback.coset,Pullback.coset,Meet.project_twice,Meet.project_twice]
  rfl

variable {A : Type} (p : c.inner.Program A)

theorem visible : c.outer.visible (c.lift p) = c.inner.visible p := by
  rw [Session.visible,lift,Joint.relay_requests,List.flatMap_map]
  rfl

theorem output : (c.lift p).run c.outer.f = p.run c.inner.f :=
  Joint.relay_run _ _ _ _ _ _ _ _

theorem used (w : c.inner.Request) (hw : c.inner.used p w) :
    c.outer.used (c.lift p) (c.send w) := by
  rw [Session.used,lift,Joint.relay_requests]
  exact List.mem_map_of_mem hw

theorem valid (w : c.inner.Request)
    (h : (c.send w).val.Good c.outer.s (c.outer.f (c.send w))) :
    w.val.Good c.inner.s (c.inner.f w) :=
  Joint.restore_good c.Z w.val (Joint.trivial_degree _ _ _ _ w) _ h

end Corridor

variable {α : Type} {Γ : Context α} {c : α → Corridor} {A : α → Type}

theorem relay (p : ∀ i, (c i).inner.Program (A i))
    (h : Route Γ (fun i => (c i).outer) (fun i => (c i).outer.used ((c i).lift (p i))))
    (degree : Num Γ (fun i => (c i).Z.degree))
    (gens : PermList Γ (fun i => (c i).Z.gens.map (c i).Z.group.subtype)) :
    Plain Γ (fun i => (c i).inner) (fun i => (c i).inner.used (p i)) := by
  refine ⟨h.size.add degree,fun i w hw => (c i).valid w (h.good _ _ ((c i).used _ _ hw)),?_⟩
  intro β Δ e inc w live q left right
  let z := fun j => tag (c (e j)).inner (w j)
  have occur := fun j => (c (e j)).used _ _ (live j)
  have data : Payload Δ (fun j => (c (e j)).outer) (fun j => (c (e j)).send (z j)) :=
    ⟨q,degree.pull e inc.port inc.value,gens.pull e inc.port inc.value,
      left.congr (fun j => (c (e j)).coset (w j) (w j).left),
      right.congr (fun j => (c (e j)).coset (w j) (w j).right)⟩
  have seen := h.send e inc (fun j => (c (e j)).send (z j)) occur data
  exact seen.congr (fun _ => rfl) (fun j => (c (e j)).response (w j)
    (h.good _ _ (occur j)))

end SessionPort
end GI.Quartic.TableRAM.Primitive

