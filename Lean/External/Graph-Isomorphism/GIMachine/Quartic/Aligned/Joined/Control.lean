module

public import GIMachine.Quartic.Aligned.Joined.Data
public import GIMachine.Link

@[expose] public section

/-!
# The control block for stabilizing the two sides

Use a continuation bit on the main register. Both tests of a
round must execute before looking at either result. The restart
loop has no external fuel parameter. The proof of termination
uses the strict rank decrease on valid traces.
-/

namespace GI.RAM.QuarticJoined

structure Pipeline where
  initial : Block
  accept : Program
  first : Block
  second : Block
  prepare : Program
  finalTrial : Block
  ordinary : Block

namespace Pipeline

def discard : Block := .basic (.op (.pop 0))

def mark (b : Bool) : Block := .basic (.op (.push 0 b))

def branch (yes no : Block) : Block := .branch (.top 0) (.seq discard yes) no

def whenPresent (next : Block) : Block := branch next (.basic .skip)

variable (P : Pipeline) (r : Router) (k : ℕ)

def begin : Block := branch (.seq (.basic P.accept) (mark true)) (mark false)

def round : Block :=
  .seq discard (.seq P.first (.seq P.second (.seq (.basic P.prepare) (.basic (r.code k)))))

def loop : Block := .loop (.top 0) (P.round r k)

def settle : Block := .seq P.initial (.seq P.begin (.seq (P.loop r k) discard))

def finish : Block := whenPresent (.seq P.finalTrial (whenPresent P.ordinary))

def solve : Block := .seq (P.settle r k) P.finish

end Pipeline

open GI.Faithful GI.Faithful.Linked

def reply {d n : ℕ} {G : Type} [Group G] (M : Faithful.Numbered d n G)
    (w : Answer G) : Bits :=
  (Faithful.Payload.cosetCodec n).option.put (w.map (GeneratorCoset.project M.action))

def retained {d n : ℕ} {G : Type} [Group G] (M : Faithful.Numbered d n G)
    (keep : Bits) : Answer G → Bits
  | none => [false]
  | some w => true :: (Driver.frame keep ++ present M w)

end GI.RAM.QuarticJoined
