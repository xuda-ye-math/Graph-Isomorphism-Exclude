module

public import Isomorphism.LogSquared.StackRAM.Wire

@[expose] public section

/-!
# Recording external probes and recursive requests in one order

The two lists checked by the semantic program are different
projections of a single list of labels. Local replay uses a third
projection, the bit script with its recursive tag still present.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.Local

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Driver (frame)

open GI.Tasks
universe u v
variable {B : Branch.{u,v,0}} {Q : Type} {A : Q → Type}
    (W : Wire B A) (P : B.Program A) (f : ∀ q, A q)
    {x root : B.Node} {R : Stack.Rule} {M : ℕ}

variable {calls more : List (B.Child x)} {qs rs : List Q} {l t : Script}

def Record (x : B.Node) (calls : List (B.Child x)) (qs : List Q) (l : Script) : Prop :=
  ∃ z : List (Wire.Label B Q x), z.filterMap Sum.getLeft? = calls ∧
    z.flatMap (Wire.requests P f x) = qs ∧ Stack.atNode W P f x z = l

variable {W P f}

theorem Record.nil : Record W P f x [] [] [] :=
  ⟨[],rfl,rfl,rfl⟩

theorem Record.append (a : Record W P f x calls qs l) (b : Record W P f x more rs t) :
    Record W P f x (calls ++ more) (qs ++ rs) (l ++ t) := by
  obtain ⟨u,rfl,rfl,rfl⟩ := a
  obtain ⟨v,rfl,rfl,rfl⟩ := b
  exact ⟨u ++ v,List.filterMap_append,List.flatMap_append,by simp [Stack.atNode]⟩

theorem Record.child (z : B.Child x) :
    Record W P f x [z] ((P.recall x z).requests f)
      [(true :: W.input (B.next x z),W.result P f (B.next x z))] :=
  ⟨[Sum.inl z],rfl,List.append_nil _,rfl⟩

theorem Record.probe (z : Q) :
    Record W P f x [] [z] [(false :: W.question z,W.answer z (f z))] :=
  ⟨[Sum.inr z],rfl,rfl,rfl⟩

theorem Record.visited (h : Record W P f x (P.trace x f) ((P.execute x).requests f) l)
    (hx : (W.input x).length ≤ M) (hy : (W.result P f x).length ≤ M)
    (ok : R (W.input x) l (W.result P f x)) : Stack.Visited W P f R M x := by
  obtain ⟨z,hc,hq,rfl⟩ := h
  exact ⟨hx,hy,z,⟨hc,hq⟩,ok⟩

end GI.LogSquared.Feedback.Local
end
