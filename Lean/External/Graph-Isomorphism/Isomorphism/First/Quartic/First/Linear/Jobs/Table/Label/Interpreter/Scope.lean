module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Conjunction
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Grouping
public import GIMachine.First.Quartic.LabelCells.Inputs

@[expose] public section

/-!
# Scoped answers and the ambient conjunction

The scope operand puts the whole result in the image of the embedding.
Every representative and every generator therefore survives reading
back through the scope. This is literal preservation of the reply tape.
Only validity of the questions actually asked is used.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

open GI.RAM.First.Listed.Merge (stream stream_eq)

namespace Scoped

variable (p : Problem)

abbrev impose (l : List (Answer p.H)) := p.S.impose p.x.r p.x.t p.hd l
abbrev raw (l : List (Answer p.H)) := p.x.conjunction p.hd (p.S.operands l)

theorem send_read (a : Answer p.x.G)
    (ha : (GeneratorCoset.interpret a).solutions ⊆ Set.range p.S.embed) :
    p.S.send (p.S.read a) = a := by
  cases a with
  | none => rfl
  | some z =>
    have hr : ∀ y ∈ Set.range p.S.embed, p.S.embed (p.S.back y) = y := by
      rintro _ ⟨x,rfl⟩
      rw [p.S.inverse x]
    change z.solutions ⊆ Set.range p.S.embed at ha
    have hrep := hr z.rep (ha (mem_rightSet_self _ _))
    obtain ⟨_,_,hsub,_⟩ := lift_coset_inside_image p.S.embed (listGroup z.generators) z.rep ha
    have hmap : (z.generators.map p.S.back).map p.S.embed = z.generators := by
      rw [List.map_map]
      exact (List.map_congr_left (g := id) fun x hx =>
        hr x (hsub (Subgroup.subset_closure hx))).trans (List.map_id _)
    simp only [Fixed.Scope.send,Fixed.Scope.read,Option.map_some,GeneratorCoset.project,
      GeneratorCoset.lift,List.append_nil,hrep,hmap]

theorem send (a : Answer p.H) : p.x.reply (p.S.send a) = wire p a := by
  cases a with
  | none => rfl
  | some z =>
    simp only [wire,Session.reply,Pullback.reply,Fixed.Scope.send,Option.map_some,
      GeneratorCoset.project,List.map_map]
    rfl

theorem log (l : List (Answer p.H)) :
    (raw p l).requests p.x.f = (impose p l).requests p.x.f := by
  rw [impose,Fixed.Scope.impose,Query.requests,Query.requests_bind,Query.requests,List.append_nil]

theorem out (l : List (Answer p.H)) (ok : p.x.valid (raw p l)) :
    p.x.result (raw p l) = wire p ((impose p l).run p.x.f) := by
  have h := Tables.Listed.conjunction_exact p.x.R p.x.r p.x.t p.hd p.x.f
    (p.S.operands l) ok
  rw [Exact,p.S.operands_exact] at h
  rw [impose,Fixed.Scope.impose,Query.run,Query.run_bind,Query.run,← send,
    send_read p _ (h.le.trans (Set.image_subset_range _ _))]

theorem operands (l : List (Answer p.H)) :
    stream p.x.R (p.S.operands l) =
      Codec.nat.put (l.length+1) ++ (wire p (Orbit.start p.base) ++
        l.flatMap (First.Listed.Merge.tag p.base)) := by
  have he (z : Answer p.H) :
      First.Listed.Merge.tag p.x.R (p.S.send z) = First.Listed.Merge.tag p.base z := send p z
  simp only [stream_eq,Fixed.Scope.operands,List.length_map,List.length_cons,
    List.flatMap_map,List.flatMap_cons,he]
  rfl

end Scoped

variable {α : Type} {Γ : Context α} {p : α → Problem}

theorem Access.scopeStart (k : Access Γ p) :
    Word Γ (fun i => wire (p i) (Orbit.start (p i).base)) :=
  (First.Quartic.LabelCells.start_word k.size k.gens).congr
    (fun i => (First.Quartic.LabelCells.start_eq (p i).base).symm)

theorem Access.operands (k : Access Γ p) (l : ∀ i, List (Answer (p i).H))
    (h : Word Γ (fun i => stream (p i).base (l i))) :
    Word Γ (fun i => stream (p i).x.R ((p i).S.operands (l i))) := by
  have parts : Word Γ (fun i => Codec.nat.put (l i).length ++
      (l i).flatMap (First.Listed.Merge.tag (p i).base)) :=
    h.congr (fun _ => stream_eq _ _)
  obtain ⟨n,rest⟩ := readNat parts
  exact ((n.add (Num.const _ 1)).put.append (k.scopeStart.append rest)).congr
    (fun i => (Scoped.operands (p i) (l i)).symm)

theorem Access.impose (k : Access Γ p) (port : Live Γ p)
    (l : ∀ i, List (Answer (p i).H))
    (active : ∀ i q, q ∈ (Scoped.impose (p i) (l i)).requests (p i).x.f → (p i).active q)
    (h : Word Γ (fun i => stream (p i).base (l i))) :
    Plays Γ (fun i => (p i).x.visible (Scoped.impose (p i) (l i)))
      (fun i => wire (p i) ((Scoped.impose (p i) (l i)).run (p i).x.f)) := by
  let raw := fun i => Scoped.raw (p i) (l i)
  have ready := port.restrict (fun i => (p i).x.used (raw i)) (fun i q hq =>
    active i q (by rw [← Scoped.log]; exact hq))
  have run := conjunction (x := fun i => (p i).x) (fun i => (p i).hd)
    (fun i => (p i).S.operands (l i)) ready k.ambient (k.operands l h)
  exact Plays.congr run (fun i => congrArg (List.flatMap (p i).x.script)
    (Scoped.log (p i) (l i))) (fun i => Scoped.out (p i) (l i) (ready.good i))

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

