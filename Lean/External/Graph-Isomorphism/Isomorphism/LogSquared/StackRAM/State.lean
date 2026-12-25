module

public import Isomorphism.LogSquared.Feedback.Compose
public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Sticky

@[expose] public section

/-!
# A linear stack of unfinished local scripts

A live state holds a job, its own reply tape, the unused external
tape and a sequence of saved jobs. Only a job and its own tape are
framed when it suspends. Framing the entire older stack at each
descent would allow exponential space growth.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Stack

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

def save (x h s : Bits) := frame x ++ (frame h ++ s)
def live (x h w s : Bits) := false :: save x h (frame w ++ s)
def stop (v : Bits) := true :: v

def finish (y w s : Bits) :=
  if s = [] then stop (report y true w)
  else live (Fields.first s) (Fields.first (Fields.skip s) ++ frame y)
    w (Fields.skip (Fields.skip s))

def send (x h w s q : Bits) :=
  if q.headD false then live (q.drop 1) [] w (save x h s)
  else if w = [] then stop (true :: q.drop 1)
  else live x (h ++ frame (Fields.first w)) (Fields.skip w) s

def move (x h w s r : Bits) :=
  if r.headD false then send x h w s (r.drop 1)
  else finish (Fields.first (r.drop 1)) w s

theorem pop (x h s y w : Bits) :
    finish y w (save x h s) = live x (h ++ frame y) w s := by
  have hn : save x h s ≠ [] := by
    intro he
    have := congrArg List.length he
    simp only [save,List.length_append,Driver.frame_length,List.length_nil] at this
    omega
  rw [finish,ite_eq_right hn,save,Fields.first_frame,Fields.skip_frame,
    Fields.first_frame,Fields.skip_frame]

theorem receive (x h w s q a : Bits) :
    send x h (frame a ++ w) s (false :: q) = live x (h ++ frame a) w s := by
  have hn : frame a ++ w ≠ [] := by
    intro he
    have := congrArg List.length he
    rw [List.length_append,Driver.frame_length,List.length_nil] at this
    omega
  simp [send,hn,Fields.first_frame,Fields.skip_frame]

theorem complete (x h w s y : Bits) :
    move x h w s (report y true []) = finish y w s := by
  change finish (Fields.first (frame y ++ [])) w s = _
  rw [Fields.first_frame]

end GI.LogSquared.Feedback.Stack
end
