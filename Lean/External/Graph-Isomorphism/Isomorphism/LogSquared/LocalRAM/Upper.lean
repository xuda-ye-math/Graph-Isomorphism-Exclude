module

public import Isomorphism.LogSquared.LocalRAM.Select
public import GIReduce.Bound.Ordinary.Exact.Preserve

@[expose] public section

/-!
# The two upper handlers share one child procedure

Degree and scale are inherited from the root. Both kinds of child
carry their own visible frame and the original root measure.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Wide.Wire.Exit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Layer
open GI.Quartic.Large.Linear.Engine
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {α : Type} {Γ : Context α} {x : α → StageInput}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM (visiblePacket)

open GI.LogSquared.Feedback

def direct (u : StageInput) : StageInput :=
  ⟨u.d,u.hd,_,u.F.direct,u.ht.direct,u.m⟩

def paired (u : StageInput) (w : u.Pair) (z : u.Twin true w) : StageInput :=
  let v := (u.stage true).pack w z
  ⟨u.d,u.hd,_,u.F.paired v,u.ht.double v,u.m⟩

def accepts (d : ℕ) (u : StageInput) : ∀ q : (u.stage true).Job, q.Reply → Script → Prop
  | .upper, a, s => u.d = d ∧ Matches (direct u) a s
  | .paired w z, a, s => u.d = d ∧ Matches (paired u w z) a s
  | .rows _, _, _ => False

variable {y : α → Job} (hy : Job.Reads Γ y)
    {β : Type} {Δ : Context β} {g : β → α}

include hy in
theorem run (inc : Inclusion Γ Δ g) (v : β → StageInput)
    (hd : ∀ i, (v i).d = (y (g i)).d)
    (hm : Num Δ (fun i => (v i).m)) (hw : Word Δ (fun i => visiblePacket (v i).F))
    (a : ∀ i, (v i).j.Reply) (s : β → Script) (ok : ∀ i, Matches (v i) (a i) (s i)) :
    Plays Δ s (fun i => (v i).j.encodeReply (a i)) := by
  have deg : Num Δ (fun i => (v i).d) := (hy.degree.weaken inc).congr (fun i => (hd i).symm)
  have sc : Num Δ (fun i => (Scales.mk (v i).d).P) :=
    (hy.scale.weaken inc).congr (fun i => congrArg (fun n => (Scales.mk n).P) (hd i).symm)
  obtain ⟨data,top⟩ := ChildTop.parse (x := v) deg (hm.put.append hw)
  exact play (Scan.given _ deg data.payload sc) data top a s ok

include hy in
theorem upper {B : α → Pass.Policy} (he : ∀ i, (B i).upper = accepts (y i).d) :
    Pass.UpperPlayer Γ B := by
  constructor
  · intro β Δ g inc v a s hm hw h
    have ok (i) := h i
    simp only [he] at ok
    exact run hy inc (fun i => direct (v i)) (fun i => (ok i).1) hm hw a s (fun i => (ok i).2)
  · intro β Δ g inc v w z a s hm hw h
    have ok (i) := h i
    simp only [he] at ok
    exact run hy inc (fun i => paired (v i) (w i) (z i)) (fun i => (ok i).1) hm hw a s
      (fun i => (ok i).2)

end GI.LogSquared.Wide.Wire.Exit
end
