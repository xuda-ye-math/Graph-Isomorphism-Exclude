module

public import Isomorphism.LogSquared.LocalRAM.Late

@[expose] public section

/-!
# Transport of late calls along the two early branches

The double branch keeps its packed coset as a tag. Reaching any
request below this branch requires reaching the paired question first.
-/

noncomputable section
set_option autoImplicit false

namespace GI.LogSquared.Feedback.Pass

open GI.Quartic.OrdinaryRAM
open GI.RAM GI.RAM.Formula GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {α β : Type} {Γ : Formula.Context α} {x : α → StageInput} {b : Bool}

open GI.Faithful

namespace Early

variable (u : StageInput) (fee : ℕ) (f : u.F.RawServices u.ht u.hd)
    (s : u.F.RawRemaining u.ht u.hd → Script)

abbrev direct : u.F.RawLateAnswers u.ht u.hd := fun q => f (.direct q)
abbrev directLog := fun q => s (.direct q)

theorem direct_trace :
    (route u fee f s).trace .upper = Late.log u fee (direct u f) (directLog u s) :=
  pullLog (Reply := RawRemaining.Reply) RawRemaining.direct f (Late.tree u fee) s

theorem direct_answer :
    u.j.encodeReply ((route u fee f s).service .upper) = Late.result u fee (direct u f) := by
  simp only [route,Frame.rawSimulated,Query.induced]
  erw [Frame.rawResolve,Query.reindex_run]
  rfl

theorem direct_reached (q : u.F.RawLateJob u.ht u.hd)
    (h : q ∈ (Late.tree u fee).requests (direct u f)) :
    RawRemaining.direct q ∈ (tree u fee).requests f :=
  below u fee f (fun _ => []) (q := .upper) List.mem_cons_self _
    (pullReached (Reply := RawRemaining.Reply) RawRemaining.direct f (Late.tree u fee) q h)

theorem row_trace (w : u.Pair) : (route u fee f s).trace (.rows w) = s (.rows w) := by
  change s (.rows w) ++ [] = _
  exact List.append_nil _

theorem row_reached (w : u.Pair) (h : Stage.Job.rows (s := u.stage false) w ∈ visited u fee f s) :
    RawRemaining.rows w ∈ (tree u fee).requests f :=
  below u fee f s h _ List.mem_cons_self

variable (w : u.Pair) (z : u.Twin false w)

abbrev twin := (u.stage false).pack w z
abbrev copy := u.double (twin u w z)
abbrev copies : (copy u w z).F.RawLateAnswers (copy u w z).ht u.hd :=
  fun q => f (.double (twin u w z) q)
abbrev copiesLog := fun q => s (.double (twin u w z) q)

theorem copy_trace :
    (route u fee f s).trace (.paired w z) =
      Late.log (copy u w z) fee (copies u f w z) (copiesLog u s w z) :=
  pullLog (Reply := RawRemaining.Reply) (RawRemaining.double (twin u w z)) f (Late.tree (copy u w z) fee) s

theorem copy_answer :
    (u.Second false w z).encodeReply ((route u fee f s).service (.paired w z)) =
      Late.result (copy u w z) fee (copies u f w z) := by
  simp only [route,Frame.rawSimulated,Query.induced]
  erw [Frame.rawResolve,Query.reindex_run]
  rfl

theorem copy_reached
    (issued : Stage.Job.paired (s := u.stage false) w z ∈ visited u fee f s)
    (q : (copy u w z).F.RawLateJob (copy u w z).ht u.hd)
    (h : q ∈ (Late.tree (copy u w z) fee).requests (copies u f w z)) :
    RawRemaining.double (twin u w z) q ∈ (tree u fee).requests f :=
  below u fee f s issued _ (pullReached (Reply := RawRemaining.Reply) (RawRemaining.double (twin u w z)) f
    (Late.tree (copy u w z) fee) q h)

end Early

end GI.LogSquared.Feedback.Pass
end
