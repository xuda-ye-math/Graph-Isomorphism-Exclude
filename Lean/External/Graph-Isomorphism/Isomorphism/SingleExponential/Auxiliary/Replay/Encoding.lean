module

public import GIMachine.Auxiliary.SingleExponential.Replay.Coset
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Order
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Flatten

@[expose] public section

/-!
# Wires for the two kinds of auxiliary jobs

A comparison stores the original problem, the retained forest and a short
coset in the original coordinates. A restriction also carries the normal
form. Its answer is tagged by whether a continuation is necessary. In the
proper case the transmitted list is exactly the ordered compressed list
of the next comparison.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive

open Formula First First.Image First.Quartic.Inflation Affine.Mixed GI.Faithful
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Equalizer
open GI.Position.BudgetTest

universe u v

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    (D : Contract.{u,v} B read c)

abbrev action (q : Instance) : q.G →* Perm q.degree :=
  (Ordered.number q.D.letters).permCongrHom.toMonoidHom.comp q.π

theorem faithful (q : Instance) : Function.Injective (action q) :=
  (Ordered.number q.D.letters).permCongrHom.injective.comp q.D.inj

def translate (x : Node B read) :=
  Solvable.reply (action (read x.p)) (some ⟨x.frame.l,x.frame.z⟩)

def verdict (x : Node B read) : x.Restriction → Bits
  | .empty _ => Codec.nat.put 0 ++ Solvable.reply (action (read x.p)) none
  | .full _ => Codec.nat.put 0 ++ translate x
  | .proper l z hs _ _ => Codec.nat.put 1 ++ translate (x.change (x.frame.cut l z hs.le))

def output : D.Job → Bits
  | .compare x => Solvable.reply (action (read x.p)) (D.result x)
  | .restrict x h => verdict x (D.ruling x h)

structure Encoding where
  data : P → Bits
  forest : ∀ p, B.State (read p) → Bits
  normal : ∀ x, D.Normal x → Bits

namespace Encoding

variable {D} (E : Encoding D)

def header (x : Node B read) :=
  Codec.nat.put (read x.p).degree ++
    (Replay.wrap (E.data x.p) ++ Replay.wrap (E.forest x.p x.frame.forest))

def frame (x : Node B read) := E.header x ++ translate x

def problem (x : Node B read) (h : D.Normal x) := Replay.wrap (E.normal x h) ++ E.frame x

def input : D.Job → Bits
  | .compare x => Codec.nat.put 0 ++ E.frame x
  | .restrict x h => Codec.nat.put 1 ++ E.problem x h

def machine : Replay.Machine D.Job where
  children := D.children
  input := E.input
  answer := output D
  fee := D.fee
  pays := D.pays

def inspection (x : Node B read) : Split x.frame ⊕ D.Normal x → Bits
  | .inl b => Codec.nat.put 0 ++ Replay.receipts ((D.comparisons x (.inl b)).map E.input)
  | .inr h => Codec.nat.put 1 ++ E.normal x h

end Encoding

variable {D} {α : Type} {Γ : Context α} {x : α → Node B read}

/-- The raw list can be long. The local operation sifts it before the
restriction crosses a recursive boundary. -/
theorem proper (hs : Num Γ (fun i => (read (x i).p).degree))
    (l : ∀ i, List (read (x i).p).G) (z : ∀ i, (read (x i).p).G)
    (lt : ∀ i, listGroup (l i) < (x i).frame.K)
    (hz : ∀ i, z i ∈ RightSet (x i).frame.K (x i).frame.z)
    (hc : ∀ i, (x i).frame.solutions ⊆ RightSet (listGroup (l i)) (z i))
    (hr : Word Γ (fun i => Solvable.reply (action (read (x i).p)) (some ⟨l i,z i⟩))) :
    Word Γ (fun i => verdict (x i) (.proper (l i) (z i) (lt i) (hz i) (hc i))) :=
  Replay.tag 1 (ScanRAM.shorten (fun i => action (read (x i).p))
    (fun i => faithful (read (x i).p)) hs (fun i => (read (x i).p).D.test)
    (fun i => (read (x i).p).D.correct) (fun i => some ⟨l i,z i⟩) hr)

end GI.RAM.Auxiliary.SingleExponential.Adaptive
