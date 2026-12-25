module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Callback.Play

@[expose] public section

/-!
# The two projections of an ordinary script

All events use the visible channel of the invoking program. Erasing
external questions must give the precise list of visited children.
Expanding child calls must give the precise list of external questions.
Neither requirement is weakened to set equality.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful

open GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine

open GI.Tasks GI.Faithful.Ordinary.Frame

namespace Callback

universe u v

section

variable {B : Branch.{u,v,0}} {Q : Type} {Y : Q → Type}
    (W : Wire B Y) (P : B.Program Y) (f : ∀ z, Y z) (x : B.Node)

def Records (visits : List (B.Child x)) (requests : List Q) (l : Script) : Prop :=
  ∃ xs : List (Wire.Label B Q x),
    l = xs.map (fun b => (W.ask x b,W.reply P f x b)) ∧
    xs.filterMap Sum.getLeft? = visits ∧ xs.flatMap (Wire.requests P f x) = requests

namespace Records

theorem nil : Records W P f x [] [] [] := ⟨[],rfl,rfl,rfl⟩

theorem question (q : Q) : Records W P f x [] [q]
    [(false :: W.question q,W.answer q (f q))] :=
  ⟨[.inr q],rfl,rfl,rfl⟩

theorem child (y : B.Child x) :
    Records W P f x [y] ((P.recall x y).requests f)
      [(true :: W.input (B.next x y),W.output (B.next x y) ((P.recall x y).run f))] :=
  ⟨[.inl y],rfl,rfl,List.append_nil _⟩

variable {W P f x}
    {c c' : List (B.Child x)} {q q' : List Q} {l l' : Script}

theorem append (h : Records W P f x c q l) (g : Records W P f x c' q' l') :
    Records W P f x (c ++ c') (q ++ q') (l ++ l') := by
  obtain ⟨s,rfl,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl,rfl⟩ := g
  exact ⟨s ++ t,List.map_append.symm,List.filterMap_append,List.flatMap_append⟩

theorem flatMap {I : Type} (a : I → List (B.Child x)) (b : I → List Q) (l : I → Script)
    (s : List I) (h : ∀ i ∈ s, Records W P f x (a i) (b i) (l i)) :
    Records W P f x (s.flatMap a) (s.flatMap b) (s.flatMap l) := by
  induction s with
  | nil => exact nil _ _ _ _
  | cons i s ih =>
    exact (h i List.mem_cons_self).append (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

end Records
end

universe w

variable {d e : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{w}} (A : AuxWire X)
    (P : (Mixed.family R e X).Program (fun z : R.Request t.rules => z.val.Reply))
    (f : R.ShortAnswers t.rules) (node : Mixed.Ticket R e ⊕ X.Job)

abbrev visible (visits : List ((Mixed.family R e X).Child node))
    (requests : List (R.Request t.rules)) (l : Script) :=
  Records (A.visible R e t.rules) P f node visits requests l

abbrev external (q : R.Request t.rules) :=
  (false :: ShortRead.Second.question j.measure q.val,q.val.wireReply (f q))

theorem direct (l : List (R.Request t.rules)) :
    visible A P f node [] l (l.map (external f)) := by
  induction l with
  | nil => exact Records.nil _ _ _ _
  | cons q l ih =>
    exact (Records.question (A.visible R e t.rules) P f node q).append ih

end Callback
end GI.Quartic.Large.Linear.Jobs.ChartRAM


