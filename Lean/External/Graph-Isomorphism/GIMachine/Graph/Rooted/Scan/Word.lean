module

public import GIReduce.Graph.Rooted.Scan.Data
public import GIMachine.Graph.Rooted.Expressions.Picture
public import GIMachine.Graph.Rooted.Expressions.Table
public import GIMachine.Graph.Rooted.Formula.Vector

@[expose] public section

/-!
# A polynomial-time final scan

The scan operates on the specified vertex mask and table expressions.
It writes a single false bit on failure and a complete sparse vector on
success. The scan never enumerates a group closure.
-/

namespace GI.Graph.Rooted.Pair

open GI.RAM.Formula

variable {α : Type} {Γ : Context α} {p : α → Picture} {t : α → Table}
variable {n a r i : α → ℕ}

theorem movers_computable (ht : Table.Computable Γ t) (ha : Num Γ a) :
    Domain.Computable Γ (fun x => movers (t x) (a x)) := by
  have image := ht.lift.image (Num.index Γ) ha.lift
  exact ⟨ht.count, Num.iteEq image ha.lift (Num.const _ 0) (Num.const _ 1)⟩

theorem imageLabel_num (hp : Picture.Computable Γ p) (ht : Table.Computable Γ t)
    (hr : Num Γ r) (hi : Num Γ i) :
    Num Γ (fun x => imageLabel (p x) (t x) (r x) (i x)) :=
  hp.oldDomain.select (ht.image hr (hp.oldDomain.rank hi))

theorem value_num (hn : Num Γ n) (hp : Picture.Computable Γ p)
    (ht : Table.Computable Γ t) (hr : Num Γ r) (hi : Num Γ i) :
    Num Γ (fun x => value (n x) (p x) (t x) (r x) (i x)) := by
  have one := Num.const Γ 1
  have label := imageLabel_num hp ht hr hi
  exact Num.iteEq (hp.old hi) one ((label.sub hn).add one) (Num.const _ 0)

theorem finish_word (hn : Num Γ n) (ha : Num Γ a) (hp : Picture.Computable Γ p)
    (ht : Table.Computable Γ t) :
    Word Γ (fun x => finish (n x) (a x) (p x) (t x)) := by
  let d := fun x => movers (t x) ((p x).oldDomain.rank (a x))
  have hd : Domain.Computable Γ d := movers_computable ht (hp.oldDomain.rank ha)
  have sel := hd.select (Num.const _ 0)
  have entries := value_num hn.lift hp.lift ht.lift sel.lift (Num.index Γ)
  have table := Word.vector hn
    (f := fun x i => value (n x) (p x) (t x) ((d x).select 0) i.val)
    (entries.reindex (fun z : Σ x, Fin (n x) => (z.1, z.2.val)))
  exact Word.iteEq hd.size (Num.const _ 0) (Word.bit _ false) ((Word.bit _ true).append table)

end GI.Graph.Rooted.Pair
