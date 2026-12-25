module

public import Isomorphism.First.Quartic.Ordinary.Affine.Entry
public import Isomorphism.First.Quartic.Ordinary.Listed.Pairs
public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Characteristic
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Site
public import GIMachine.First.Quartic.Projection.Listed.Merge.Compact

@[expose] public section

/-!
# The affine arm of the ordinary return

Read the two slice lists and the incoming paired coset. The chart and
the compacted generators supply a solvable affine frame at the unique
position. The returned coset is shortened before restoring the original
pair encoding and the success tag.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Engine.Affine

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.RAM.QuarticProjection GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation.Solvable (Solver siteAnswer)
open GI.Faithful GI.Faithful.Layer

variable {α : Type} {Γ : Context α} {x : α → Sample} {B U : ∀ i, (x i).Slice}
    {z : ∀ i, (x i).t.Pairs}

theorem chart (hx : Given Γ x phase) (hb : At Γ x B) (hu : At Γ x U)
    (v : ∀ i, (B i).VectorLayer (U i)) :
    GI.RAM.First.Quartic.Inflation.Affine.Chart Γ
      (fun i => (x i).t) B U (fun i => index (x i)) :=
  ⟨⟨hx.n, Num.const Γ 1, Num.const Γ 0⟩,
    Inflation.Linear.characteristic_num (J := fun i => (x i).t.J) B U v hx.n hb hu, hb, hu⟩

theorem argument (hx : Given Γ x phase) (hz : AtPairs Γ x z) :
    Word Γ (fun i => (model (x i)).coset (input (x i) (z i))) := by
  have hn := Pairs.points x hx.n
  have h := (Pairs.convert x z hx.n).mp hz
  exact Listed.Merge.compact (fun i => model (x i)) (fun i => arg (x i) (z i)) hn
    (Pullback.content (fun i => Wreath.square (x i).t.faithful)
      (fun i => (z i).answer) (hn.add hn) h)

theorem solve_word (solve : Solver)
    (hx : Given Γ x phase) (hb : At Γ x B) (hu : At Γ x U) (hz : AtPairs Γ x z)
    (hs : ∀ i, SolvableSection (B i).group (U i).group) (v : ∀ i, (B i).VectorLayer (U i))
    (agree : ∀ i a, (z i).answer = some a → (x i).t.agrees (U i) a) :
    Word Γ (fun i => result (x i) (B i) (U i) (z i) (hs i) (v i) (agree i)) := by
  have hn := Pairs.points x hx.n
  let a := fun i => input (x i) (z i)
  let e := fun i => site (x i) (B i) (U i) (z i) (v i) (agree i)
  obtain ⟨hg,hr⟩ := Pullback.parts (fun i => Wreath.square (x i).t.faithful)
    a (hn.add hn) (argument hx hz)
  have h := siteAnswer (v := v) (a := a) solve (chart hx hb hu v)
    hs e hg hr (fun i => small (x i) (z i))
  exact Listed.Merge.shorten (fun i => model (x i))
    (fun i => output (x i) (B i) (U i) (z i) (hs i) (v i) (agree i)) hn h

theorem from_agreement (solve : Solver)
    (hx : Given Γ x phase) (hb : At Γ x B) (hu : At Γ x U) (hz : AtPairs Γ x z)
    (h : ∀ i, (B i).group ≤ (U i).group)
    (hs : ∀ i, SolvableSection (B i).group (U i).group) (v : ∀ i, (B i).VectorLayer (U i))
    (agree : ∀ i a, (z i).answer = some a → (x i).t.agrees (U i) a) :
    AtPairs Γ x (fun i => (x i).t.nextPair (B i) (U i) (h i)
      (.linear (cap := ((x i).threshold phase)) (hs i) (v i)) (z i)) := by
  apply (Pairs.convert x _ hx.n).mpr
  have hr := solve_word solve hx hb hu hz hs v agree
  exact (((Pairs.convert x z hx.n).mp hz).iteTop hr (Word.bit Γ false)).congr
    fun i => select (phase := phase) (x i) (B i) (U i) (z i) (hs i) (v i) (agree i) (h i)

theorem step (solve : Solver)
    (hx : Given Γ x phase) (hb : At Γ x B) (hu : At Γ x U) (hz : AtPairs Γ x z)
    (h : ∀ i, (B i).group ≤ (U i).group)
    (hs : ∀ i, SolvableSection (B i).group (U i).group) (v : ∀ i, (B i).VectorLayer (U i))
    (_short : ∀ i, (x i).short (z i))
    (agree : ∀ i a, (z i).answer = some a → (x i).t.agrees (U i) a) :
    AtPairs Γ x (fun i => (x i).t.nextPair (B i) (U i) (h i)
      (.linear (cap := ((x i).threshold phase)) (hs i) (v i)) (z i)) :=
  from_agreement solve hx hb hu hz h hs v agree

end GI.Quartic.Large.Linear.Engine.Affine
