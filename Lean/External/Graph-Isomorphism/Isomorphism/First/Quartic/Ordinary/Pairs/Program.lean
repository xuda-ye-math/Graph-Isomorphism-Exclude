module

public import Isomorphism.First.Quartic.Ordinary.Pairs.Read
public import Isomorphism.First.Quartic.Ordinary.Pairs.Recover

@[expose] public section

/-!
# Returning an ordinary answer after the pair walk

The final projection first selects one component of the pair.
A second projection forgets the unique wreath coordinate. Both
compressions are executed on the numbered permutations.
-/

namespace GI.Quartic.Large.Linear.Engine.Pairs

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables GI.RAM.QuarticProjection

variable {α : Type} {Γ : Context α} {x : α → Sample}

theorem recoverSingle (hx : Given Γ x phase) (y : ∀ i, (x i).t.Reply) (hy : AtReply Γ x y) :
    Word Γ (fun i => (x i).j.encodeReply ((x i).j.recoverSingle (x i).hd (y i))) := by
  let u := fun i => (x i).j.cover.group.subtype
  let z := fun i => (y i).map (GeneratorCoset.project (Pair.base _))
  have h : Word Γ (fun i => ShortRead.Pullback.reply (u i) (z i)) :=
    hy.congr (fun i => project (u i) (Pair.base _) (y i))
  exact Cyclic.shorten u (fun i => (x i).j.cover.group.subtype_injective)
    (fun i => Fibers.member (x i).j.numbered)
    (fun i => Fibers.member_spec (x i).j.numbered) z hx.n h

theorem finishReply (hx : Given Γ x phase) (z : ∀ i, (x i).t.Pairs) (hz : AtPairs Γ x z) :
    AtReply Γ x (fun i => (x i).t.finishPairs (z i)) :=
  (reply x _ hx.n).mpr
    (Cyclic.finish (d := fun i => (x i).d) (t := fun i => (x i).t)
      z (points x hx.n) ((convert x z hx.n).mp hz))

theorem finish (hx : Given Γ x phase) (z : ∀ i, (x i).t.Pairs) (hz : AtPairs Γ x z) :
    Word Γ (fun i => (x i).j.encodeReply
      ((x i).j.recoverSingle (x i).hd ((x i).t.finishPairs (z i)))) :=
  recoverSingle hx _ (finishReply hx z hz)

end GI.Quartic.Large.Linear.Engine.Pairs

