module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Pair

@[expose] public section

/-!
# Emitting both ordered families

The small coordinates follow the mask order. The three coordinates
are the chosen pair followed by the complement of their union. The
trivial group needs only its tag.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential
open First.Quartic.LabelScheme TreeWire

variable {α : Type} {Γ : Context α} {q : α → Instance}
    {x : ∀ i, Frame Forest.history (q i)}

private theorem smallBlocks {q : Instance} {x : Frame Forest.history q}
    (P : Forest.Pieces (Forest.group x)) (hs : Forest.Series (Forest.group x)) :
    DomainWire.blocks (Forest.Output.narrow P hs) = Forest.Order.list q P.sets := by
  refine Eq.trans ?_ (Forest.Order.forget q P.sets)
  rw [Forest.Order.entries,List.map_ofFn]
  rfl

private theorem threeBlocks {q : Instance} {x : Frame Forest.history q}
    (P : Forest.Pieces (Forest.group x)) (hs : Forest.Series (Forest.group x)) (hp : 0 < q.degree) :
    DomainWire.blocks (Forest.Output.three P hs hp) =
      [(Forest.Output.pair P).1,(Forest.Output.pair P).2,
        ((Forest.Output.pair P).1 ∪ (Forest.Output.pair P).2)ᶜ] := by
  rw [DomainWire.blocks,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  rfl

theorem complement (q : α → Instance) (a : ∀ i, Finset (q i).X)
    (h : Cover.Shown Γ (fun i => board (q i)) a) :
    Cover.Shown Γ (fun i => board (q i)) (fun i => (a i)ᶜ) := by
  let n := fun i => (q i).degree
  have t := Cover.Shown.atSlot (Γ := Γ.bindFin n) (A := fun z => board (q z.1))
    (I := fun z => a z.1) (h.liftFin n) Sigma.snd (Num.finIndex Γ n)
  apply Cover.Shown.make (Cover.Shown.size h)
  exact (bit_not t).congr fun _ => by simp only [Finset.mem_compl]

namespace Input

variable (v : Input Γ x)
include v

theorem display (P : ∀ i, Forest.Pieces (Forest.group (x i)))
    (h : Family Γ q (fun i => (P i).sets)) (hs : ∀ i, Forest.Series (Forest.group (x i)))
    (hp : ∀ i, 0 < (q i).degree) :
    Word Γ (fun i => DomainWire.encode (Forest.Output.display (P i) (hs i) (hp i))) := by
  refine DomainWire.build (d := fun i => Forest.Output.narrow (P i) (hs i))
    (e := fun i => Forest.Output.three (P i) (hs i) (hp i))
    (Archive.Visible.congr h (fun _ => (smallBlocks _ _).symm)) ?_
  obtain ⟨a,b⟩ := v.pair P h
  have c := complement q _ (Cover.Shown.union a b)
  have r := Archive.Records.append (Archive.single (f := id) a)
    (Archive.Records.append (Archive.single (f := id) b) (Archive.single (f := id) c))
  apply Archive.Records.congr r
  intro i
  dsimp only
  rw [threeBlocks]
  rfl

theorem result (h : ∀ i, (Forest.tree (x i)).Finished (Forest.group (x i)))
    (hn : ∀ i, Forest.group (x i) ≠ ⊥) :
    Word Γ (fun i => DomainWire.encode (Forest.Output.result (h i) (hn i))) :=
  v.display (fun i => Forest.Output.pieces (h i) (hn i))
    (v.pieces (fun i => (h i).crown)) (fun i => (h i).crown.reduced.series (h i).crown.valid)
    (fun i => Forest.Output.positive (h i) (hn i))

end Input
end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM
