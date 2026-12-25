module

public import Isomorphism.First.Quartic.LabelStack.Dispatch

@[expose] public section

/-!
# Typed descriptions of local rules

The executable control sees just bits. Typed witnesses describe the
graph of an individual operation and do not occur in the program.
The selector for a fresh call reads a unary constructor tag. A return
selector moves a single bit from the saved frame to the front.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack

open GI.RAM GI.RAM.First GI.RAM.First.Labels GI.RAM.Formula
open GI.RAM.First.Quartic.LabelStack

universe v

variable {ι : Type v} {E : Instructions}

def rule (B : ι → Base) (x : ι → Bits) (a : ι → Jump) (l : ∀ i, List (B i).Request) :
    Instructions :=
  fun D u j r => ∃ i, B i = D ∧ x i = u ∧ a i = j ∧ HEq (l i) r

theorem apply_rule {B : ι → Base} {x : ι → Bits} {a : ι → Jump}
    {l : ∀ i, List (B i).Request} (i : ι) : rule B x a l (B i) (x i) (a i) (l i) :=
  ⟨i,rfl,rfl,rfl,HEq.rfl⟩

theorem effective_rule {B : ι → Base} {x : ι → Bits} {a : ι → Jump}
    {l : ∀ i, List (B i).Request} (run : Run B x (fun i => (a i).word) l) :
    Effective (rule B x a l) := by
  intro κ D u j r good
  choose i hD hu hj hr using good
  have eq : B ∘ i = D := funext hD
  subst D
  have eq' : (fun t => l (i t)) = r := funext (fun t => eq_of_heq (hr t))
  rw [← funext hu,← funext hj,← eq']
  exact run.pull i

def prepare (x y : ι → Bits) (E : Instructions) : Instructions :=
  fun D u j r => ∃ i, u = x i ∧ E D (y i) j r

theorem effective_prepare {x y : ι → Bits} (g : Transform x y) (h : Effective E) :
    Effective (prepare x y E) := by
  intro κ D u j r good
  choose i hu hr using good
  rw [funext hu]
  exact (h D _ j r hr).after (g.pull i)

structure Fresh where
  header : Bits
  kind : ℕ
  data : Bits
  table : Bits

namespace Fresh

variable (z : Fresh)

def input := pair z.header (pair (Codec.nat.put z.kind ++ z.data) z.table)

def code (k : ℕ) : Bits := if k = 0 then [false] else if k = 1 then [true,false] else [true,true]

def tagged := code z.kind ++ pair z.header (pair z.data z.table)

theorem expose : Transform input tagged := by
  intro α Γ f h
  obtain ⟨hh,hr⟩ := readPair h
  obtain ⟨hp,ht⟩ := readPair hr
  obtain ⟨hk,hd⟩ := readNat hp
  have hc : Word Γ (fun i => code (f i).kind) :=
    Word.iteEq hk (Num.const _ 0) (Word.const _ [false])
      (Word.iteEq hk (Num.const _ 1) (Word.const _ [true,false]) (Word.const _ [true,true]))
  exact hc.append (writePair hh (writePair hd ht))

end Fresh

structure Return where
  kind : Bool
  saved : Bits
  answers : Bits

namespace Return

variable (z : Return)

def input := pair (z.kind :: z.saved) z.answers

def tagged := z.kind :: pair z.saved z.answers

theorem expose : Transform input tagged := by
  intro α Γ f h
  obtain ⟨hs,ha⟩ := readPair h
  have h' : Word Γ (fun i => [(f i).kind] ++ (f i).saved) := hs
  obtain ⟨hb,hu⟩ := Labels.splitAt h' (Num.const _ 1)
  exact hb.append (writePair hu ha)

end Return

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
