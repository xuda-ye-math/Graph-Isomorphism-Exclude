module

public import Isomorphism.First.Quartic.Ordinary.RowWeight.Charge
public import GIReduce.Abelian.Heavy.Series

@[expose] public section

/-!
# The total mass above a displayed normal subgroup

The index scan replays the same normal series as the charge calculation.
When a node contains the source it remains fixed, and the unused indices
carry charge zero. This lets a single bounded loop compute the total for
all inputs, regardless of the actual number of chief steps.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Weight

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Service GI.Vector.Affine.Search GI.Abelian.Heavy

section Semantics

variable (v : Atom.View) (s : List v.G) (hs : listGroup s = ⊤)
    (A B : NodeAt v)

def bill :=
  if he : B.includes v.D s then 0
  else
    let u := B.oneStep v.D s hs (Enumerate.proper v s B he)
    Compute.charge v.D B u.upper (Compute.layer B u)

theorem sum_bill (k : ℕ) (ha : A.group ≤ B.group)
    (h : Nat.card v.G ≤ 2^k * Nat.card B.group) :
    ((Compute.Series.loop v.D s hs A k B ha h).rows.map (Compute.Row.weight v.D)).sum =
      ∑ i ∈ Finset.range k, bill v s hs ((Enumerate.next v s hs)^[i] B) := by
  induction k generalizing B with
  | zero => rw [Compute.Series.loop,Finset.range_zero,Finset.sum_empty]; rfl
  | succ k ih =>
    rw [Compute.Series.loop]
    dsimp only
    split
    next he =>
      have hn : Enumerate.next v s hs B = B := dite_eq_left he
      simp [Compute.Series.finish,Function.iterate_fixed hn,bill,he]
    next he =>
      have hn : Enumerate.next v s hs B =
          (B.oneStep v.D s hs (Enumerate.proper v s B he)).upper := dite_eq_right he
      simp only [Compute.Series.advance,List.map_cons,List.sum_cons,ih,Finset.sum_range_succ',
        Function.iterate_succ_apply,Function.iterate_zero_apply,hn]
      rw [add_comm,bill,dite_eq_right he]
      rfl

theorem sum_total :
    Compute.total v.D s hs A =
      ∑ i ∈ Finset.range (Fintype.card v.X ^ 2),
        bill v s hs ((Enumerate.next v s hs)^[i] A) := by
  unfold Compute.total Compute.Series.build
  apply sum_bill

end Semantics

variable {α : Type} {Γ : Formula.Context α} (v : α → Atom.View)
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (B : ∀ i, NodeAt (v i)) (hn : Num Γ (fun i => (v i).n))
    (hg : Shown Γ v s) (hb : Shown Γ v (fun i => (B i).gens))

include hn hg hb

theorem cost : Num Γ (fun i => bill (v i) (s i) (hs i) (B i)) := by
  refine cases_word (Enumerate.halt v s B hn hg hb) ?_ ?_
  · apply Word.congr (Num.const _ 0).ones
    intro i
    simp only [bill,dite_eq_left i.property]
  let e := @Subtype.val α (fun i => ¬ (B i).includes (v i).D (s i))
  let u := fun i => (B (e i)).oneStep (v (e i)).D (s (e i)) (hs (e i))
    (Enumerate.proper _ _ _ i.property)
  have hu := Affine.Nonprincipal.oneStep (Γ := Γ.reindex e) (fun i => v (e i))
    (fun i => s (e i)) (fun i => hs (e i)) (fun i => B (e i))
    (fun i => Enumerate.proper _ _ _ i.property)
    (hn.reindex e) (Word.reindex hg e) (Word.reindex hb e)
  have hx := charge (fun i => v (e i)) (fun i => B (e i)) (fun i => (u i).upper)
    (fun i => Compute.layer _ (u i)) (hn.reindex e) (Word.reindex hb e) hu.1
  apply Word.congr hx.ones
  intro i
  simp only [bill,dite_eq_right i.property,e,u]

theorem total : Num Γ (fun i => Compute.total (v i).D (s i) (hs i) (B i)) := by
  have m := (hn.mul hn).congr (n := fun i => Fintype.card (v i).X ^ 2)
    (fun i => by rw [pow_two,(v i).size])
  have hd := Enumerate.replay (Γ := Γ.bind) (fun z => v z.1) (fun z => s z.1)
    (fun z => hs z.1) (fun z => B z.1) hn.lift hg.lift hb.lift (Num.index Γ)
  have hc := cost (Γ := Γ.bind) (fun z => v z.1) (fun z => s z.1)
    (fun z => hs z.1) _ hn.lift hg.lift hd
  exact (Num.sum' m hc).congr fun i => (sum_total (v i) (s i) (hs i) (B i)).symm

end GI.Quartic.OrdinaryRAM.Regular.Rows.Weight

