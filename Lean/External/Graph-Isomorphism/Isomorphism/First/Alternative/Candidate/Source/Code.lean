module

public import GIMachine.Driver.Stack
public import GIMachine.Link

@[expose] public section

/-!
# A finite pair of entry and resumption programs

At a call the stop register receives a single true bit. An enclosing
sequence or branch adds one bit to the saved word, recording which
subtree to re-enter. A loop always re-enters its body and needs no
extra bit. Its false stop bit marks ordinary termination for cleanup.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate.Source

open GI.RAM GI.RAM.Driver

def tag (save stop : ℕ) (f : Bool) : Program :=
  .branch (.top stop) (.op (.push save f)) .skip

def route (save : ℕ) (left right : Program) : Program :=
  .branch (.top save) (.seq (.op (.pop save)) right) (.seq (.op (.pop save)) left)

def follow (save stop : ℕ) (q : Program) : Program :=
  .branch (.top stop) (.op (.push save false)) (.seq q (tag save stop true))

def cleanup (stop : ℕ) : Program := .branch (.top stop) .skip (.op (.pop stop))

def cycle (stop : ℕ) (b : Test) (p : Program) : Program :=
  .seq (.loop (.empty stop) (.branch b p (.op (.push stop false)))) (cleanup stop)

def sequence (save stop : ℕ) (p q : Code) : Code :=
  ⟨.seq p.enter (follow save stop q.enter),
    route save (.seq p.resume (follow save stop q.enter)) (.seq q.resume (tag save stop true))⟩

def choose (save stop : ℕ) (b : Test) (p q : Code) : Code :=
  ⟨.branch b (.seq p.enter (tag save stop false)) (.seq q.enter (tag save stop true)),
    route save (.seq p.resume (tag save stop false)) (.seq q.resume (tag save stop true))⟩

def repeatBody (stop : ℕ) (b : Test) (p : Code) : Code :=
  let loopCode := cycle stop b p.enter
  ⟨loopCode, .seq p.resume loopCode⟩

def compile (save stop : ℕ) : Block → Code
  | .basic p => ⟨p,.skip⟩
  | .call => ⟨.op (.push stop true),.skip⟩
  | .seq p q => sequence save stop (compile save stop p) (compile save stop q)
  | .branch b p q => choose save stop b (compile save stop p) (compile save stop q)
  | .loop b p => repeatBody stop b (compile save stop p)

/-- A fixed multiplicative overhead. Its value depends only on syntax. -/
def factor : Block → ℕ
  | .basic _ => 1
  | .call => 2
  | .seq p q | .branch _ p q => factor p + factor q + 12
  | .loop _ p => factor p + 12

end GI.Graph.FirstPlans.Alternative.Candidate.Source
