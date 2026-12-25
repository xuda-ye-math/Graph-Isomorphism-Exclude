module

public import Isomorphism.LogSquared.LocalRAM.FirstLog
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Paths

@[expose] public section

/-!
# Two optional restorations of a row answer

Only the current coset selects the next call. The first reply can
therefore suppress the second call. The initial comparison has its
own script, which can already contain recursive calls.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

structure Plan (V I Y : Type) where
  target : I → StageInput
  first : V → I
  second : V → I
  pull : ∀ q, (target q).j.Reply → Option V
  out : Option V → Y

namespace Plan

variable {V I Y : Type} (D : Plan V I Y)

abbrev Replies := ∀ q, (D.target q).j.Reply

def step (r : D.Replies) (g : V → I) (z : Option V) :=
  z.bind fun u => D.pull (g u) (r (g u))

def path (z : Option V) (r : D.Replies) :=
  (z.map D.first).toList ++ ((D.step r D.first z).map D.second).toList

def result (z : Option V) (r : D.Replies) :=
  D.out (D.step r D.second (D.step r D.first z))

def Accepts (initial : Option V → Script → Prop) (answer : Y) (s : Script) : Prop :=
  ∃ z l, initial z l ∧ ∃ (r : D.Replies) (t : I → Script),
    (∀ q ∈ D.path z r, Exit.Matches (D.target q) (r q) (t q)) ∧
    answer = D.result z r ∧ s = l ++ (D.path z r).flatMap t

end Plan

end Bilateral
end GI.LogSquared.Wide.Wire
end
