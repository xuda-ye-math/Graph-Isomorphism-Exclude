module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Conjunction
public import GIMachine.First.Quartic.Terminal.Digits
public import GIMachine.First.Quartic.LabelCells.Inputs

@[expose] public section

/-!
# Scope and visible ambient data for a subset computation

The cluster recurrence uses the original scope. The recurrence
inside one long cluster uses a point-stabilizer scope. Both operate
over exactly the same numbered ambient group and short port.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Subsets

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Terminal
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Label.Frontier

structure Place where
  x : Session
  hd : 1 ≤ x.d
  H : Type
  [group : Group H]
  S : Fixed.Scope x.R H

attribute [instance] Place.group

namespace Place

variable (p : Place)

abbrev base := p.S.base
abbrev Cmd := p.x.Program (Answer p.H)
abbrev wire := Pullback.reply p.base.action
abbrev log {A : Type} (q : p.x.Program A) := q.requests p.x.f
abbrev visible {A : Type} (q : p.x.Program A) := p.x.visible q
abbrev out (q : p.Cmd) := p.wire (q.run p.x.f)
abbrev used {A : Type} (q : p.x.Program A) := p.x.used q

def vector {m : ℕ} (c : Fin m → Answer p.H) :=
  ((Payload.cosetCodec p.x.s).option.vector m).put
    (fun i => (c i).map (GeneratorCoset.project p.base.action))

theorem vector_eq {m : ℕ} (c : Fin m → Answer p.H) :
    p.vector c = Codec.nat.put m ++ (List.finRange m).flatMap (fun i => p.wire (c i)) := by
  simp only [vector,wire,Pullback.reply,Codec.vector,Codec.via,Codec.list,List.ofFn_eq_map,
    List.length_map,List.length_finRange,List.flatMap_map]

theorem vector_get {m : ℕ} (c : Fin m → Answer p.H) (i : Fin m) :
    First.Listed.Merge.entry p.x.s (p.vector c) i.val = p.wire (c i) := by
  let v := fun j => (c j).map (GeneratorCoset.project p.base.action)
  have h := (Restrict.skips_cell p.x.s).record v [] i
  rw [List.append_nil] at h
  exact h

end Place

structure Data {α : Type} (Γ : Context α) (p : α → Place) : Prop where
  size : Num Γ (fun i => (p i).x.s)
  gens : PermList Γ (fun i => (p i).base.gens.map (p i).base.action)
  ambient : Word Γ (fun i => (p i).x.reply (Orbit.start (p i).x.R))

variable {α β : Type} {Γ : Context α} {p : α → Place}

theorem Data.weaken (h : Data Γ p) {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Data Δ (fun i => p (e i)) :=
  ⟨h.size.pull e inc.port inc.value,h.gens.pull e inc.port inc.value,
    h.ambient.pull e inc.port inc.value⟩

theorem Data.start (k : Data Γ p) :
    Word Γ (fun i => (p i).wire (Orbit.start (p i).base)) :=
  (First.Quartic.LabelCells.start_word k.size k.gens).congr
    (fun i => (First.Quartic.LabelCells.start_eq (p i).base).symm)

end GI.Quartic.TableRAM.Primitive.Labelled.Subsets

