module

public import Isomorphism.LogSquared.StackRAM.Wire
public import Isomorphism.LogSquared.StairRAM.Tree

@[expose] public section

/-!
# Encoding a reached tree without adding a physical question tag

Internal labels distinguish child calls from short external calls.
The outer protocol sees only the original short question and answer.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}


universe i
open GI.Tasks
open GI.Quartic.OrdinaryRAM (Reach)
variable {u : ℕ}

abbrev TaskTree (x : Job) (c : Rules) (w u : ℕ) := Tree.{i,i} x.F c w u

variable {x : Job}

abbrev Restricted (x : Job) (c : Rules) (w u : ℕ) := Limited x.F c w u

def supply (x : Job) (P : Projections c w) (f : Responses) (e : ℕ)
    (z : Restricted x c w u) : Wide.reply z := x.responses P f e z.val

structure Format (T : TaskTree.{i} x c w u) where
  read : T.B.Node → Bits
  write : ∀ t, T.B.Reply t → Bits
  output : ∀ a, write T.root a = x.j.encodeReply (cast T.result a)

variable {T : TaskTree.{i} x c w u}

def Format.wire (a : Format T) :
    GI.Quartic.OrdinaryRAM.Wire T.B (Wide.reply (F := x.F) (c := c) (w := w) (u := u)) where
  input := a.read
  output := a.write
  question z := ShortRead.Second.question x.j.measure z.val.val
  answer z := z.val.val.wireReply

theorem Format.log (a : Format T) (P : Projections c w) (f : Responses) (e : ℕ) :
    ((T.program.execute T.root).requests (x.supply P f e)).map
      (a.wire.pair (x.supply P f e)) =
    events (T.program.execute T.root) (x.supply P f e) (fun z => x.exchange P f e z.val) :=
  (events_singleton _ _ (a.wire.pair (x.supply P f e))).symm

theorem Format.answer (a : Format T) (P : Projections c w) (f : Responses) (e : ℕ) :
    a.wire.result T.program (x.supply P f e) T.root =
      x.j.encodeReply (cast T.result ((T.program.execute T.root).run (x.supply P f e))) :=
  a.output _

end Job

end GI.LogSquared.Wide.Wire
end
