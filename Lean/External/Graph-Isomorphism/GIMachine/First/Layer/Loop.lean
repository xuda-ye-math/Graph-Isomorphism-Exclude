module

public import GIMachine.First.Layer.Mark
public import GIMachine.First.Sweep.Bounded

@[expose] public section

/-!
# A marked loop with a fixed final action

Removing a marker consumes no calls. A loop step preserves every
occurrence in the ordered reply trace, including repeated requests.
-/

noncomputable section

namespace GI.RAM.First.Level

open Sweep

def body (deg : ℕ) (prepare : Program) (stage : Block) :=
  Block.seq (.basic pop)
    (.seq (.basic prepare) (.seq stage (.basic (marker.code (deg+4)))))

def finishCode (deg : ℕ) :=
  Block.seq (.basic pop) (.basic (finish.code (deg+4)))

def walk (deg : ℕ) (prepare : Program) (stage : Block) :=
  Block.seq (.loop (.top 0) (body deg prepare stage)) (finishCode deg)

def program (deg : ℕ) (prepare : Program) (stage : Block) :=
  Block.seq (.basic (marker.code (deg+4))) (walk deg prepare stage)

variable {Q : Type*} {port : Q → State → State → Prop} {s t u : State}
    {a b : Block} {n m : ℕ} {l r : List Q} {v : Test}

theorem last (ht : v.eval s = false) (he : LocalRun port b s t l n) :
    LocalRun port (.seq (.loop v a) b) s t l (2+n) :=
  (LocalRun.stop ht).seq he

theorem next (ht : v.eval s = true) (ha : LocalRun port a s t l n)
    (hb : LocalRun port (.seq (.loop v a) b) t u r m) :
    LocalRun port (.seq (.loop v a) b) s u (l ++ r) (1+n+m) := by
  obtain ⟨_,ea,na⟩ := ha
  obtain ⟨_,eb,nb⟩ := hb
  cases eb with
  | seq hloop hend =>
    rw [← List.append_assoc]
    exact ⟨_,(Block.Eval.step ht ea hloop).seq hend,by omega⟩

end GI.RAM.First.Level
