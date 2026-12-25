module

public import Isomorphism.First.Quartic.Ordinary.Listed.One
public import Isomorphism.First.Quartic.Ordinary.Listed.Pairs
public import GIMachine.First.Quartic.Projection.Listed.Merge.Compact

@[expose] public section

/-!
# Reading the one marked point

The two visible lists determine the degree of the kernel action.
Only the lower list is needed to compare the two local differences.
The whole traversal runs on a single pair of correlated cosets.
-/

namespace GI.Quartic.Large.Linear.Engine.Listed

variable {phase : Phase}

open GI.Faithful GI.RAM GI.RAM.Formula GI.RAM.ShortRead
open GI.RAM.QuarticProjection.Inflation.Marked
open GI.RAM.QuarticProjection.Listed.Anchor

variable {α : Type} {Γ : Context α} {x : α → Sample} {B U : ∀ i, (x i).Slice}
    (hx : Given Γ x phase) (hb : At Γ x B) (hu : At Γ x U)
    (h : ∀ i, (B i).group ≤ (U i).group) (hw : ∀ i, (B i).width (U i) ≤ ((x i).threshold phase))

include hx hb hu hw

theorem compare_word (p : ∀ i, (M (x i) (B i) (U i) (h i)).Pair)
    (hp : Word Γ (fun i => (M (x i) (B i) (U i) (h i)).coset (p i))) :
    Word Γ (fun i => (M (x i) (B i) (U i) (h i)).answer
      (compare (x i) (B i) (U i) (h i) (p i))) := by
  let t := fun i => (x i).t
  let m := fun i => M (x i) (B i) (U i) (h i)
  let := fun i => finite (t i) (B i) (U i) (h i)
  let := fun i => equality (t i) (B i) (U i) (h i)
  let R := fun i => marks (t i) (B i) (U i) (h i)
  have n := Pairs.points x hx.n
  have width := First.Quartic.Inflation.Plan.width_num
    (J := fun i => (t i).J) hx.n hb hu h hx.cap hw
  have deg := ((n.add n).add ((Num.const Γ 1).mul width)).congr
    (fun i => (card (t i) (B i) (U i) (h i)).symm)
  have input := QuarticProjection.Listed.Merge.compact m p (n.add n) hp
  exact QuarticProjection.Cyclic.single
    (Y := fun i => points (t i) (B i) (U i) (h i))
    (fun i => (R i).action) (fun i => (R i).anchor ((0 : Fin 1),1))
    (fun i => action (t i) (B i) (U i) (h i)) (fun i => (m i).compact (p i))
    (n.add n) deg
    (slice t B U h (fun _ => (0 : Fin 1)) (Num.const Γ 1) hx.n (Num.const Γ 0) hb) input

theorem value (a : ∀ i, GeneratorCoset (Pairs.Item (x i)))
    (ha : ∀ i, (x i).t.agrees (U i) (a i))
    (input : Word Γ (fun i => Pullback.coset (Pairs.action (x i)) (a i))) :
    Word Γ (fun i => Pullback.reply (Pairs.action (x i))
      (trial (x i) (B i) (U i) (h i) (a i) (ha i)).answer) := by
  let t := fun i => (x i).t
  let m := fun i => M (x i) (B i) (U i) (h i)
  let p := fun i => start (x i) (B i) (U i) (h i) (a i) (ha i)
  let z := fun i => compare (x i) (B i) (U i) (h i) (p i)
  have n := Pairs.points x hx.n
  have read := graph_word t B U h a (fun i _ hy => ha i _ hy) n input
  have result := compare_word hx hb hu h hw p read
  have once := QuarticProjection.Listed.Merge.shorten m z (n.add n) result
  have twice := QuarticProjection.Listed.Merge.shorten m
    (fun i => (m i).shorten (z i)) (n.add n) once
  apply (back_word t B U h (fun i => (m i).shorten ((m i).shorten (z i))) n twice).congr
  intro i
  rw [trial_eq]

end GI.Quartic.Large.Linear.Engine.Listed
