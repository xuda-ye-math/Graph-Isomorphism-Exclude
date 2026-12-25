module

public import GIReduce.Auxiliary.SingleExponential.Forest.Output
public import Isomorphism.SingleExponential.Auxiliary.Replay.TreeMotion
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Listed

@[expose] public section

/-!
# Restricting and masking displayed permutations

The order on a domain is the restriction of the original letter list.
The forward map reads the original index from the filtered list, while
the inverse map finds the unique occurrence of that index.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.DomainWire

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open First.Quartic.LabelScheme TreeWire

abbrev table (q : Instance) (g : Equiv.Perm q.X) := (board q).rank.permCongr g

variable {α : Type} {Γ : Context α} (q : α → Instance) (U : ∀ i, Finset (q i).X)
    (h : Cover.Shown Γ (fun i => board (q i)) U)

include h

theorem unrank (j : ∀ i, Fin (U i).card) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((board (q i)).rank ((Display.number (q i) (U i)).symm (j i)).val).val) := by
  let l := fun i => (q i).D.letters.inside (U i)
  let f := fun i x => ((board (q i)).rank x).val
  apply (Restrict.get_num (xs := fun i => (l i).map (f i)) (i := fun i =>
    ⟨(j i).val,by rw [List.length_map,show (l i).length = _ from
      (q i).D.letters.inside_length (U i)]; exact (j i).isLt⟩) (Cover.Shown.inside h) hj).congr
  intro i
  rw [List.get_eq_getElem,List.getElem_map]
  rfl

theorem rank (a : ∀ i, U i) (ha : Num Γ (fun i => ((board (q i)).rank (a i).val).val)) :
    Num Γ (fun i => (Display.number (q i) (U i) (a i)).val) := by
  let n := fun i => (U i).card
  let p := fun z : Σ i, Fin (n i) => q z.1
  let e := fun i => Display.number (q i) (U i)
  have u := unrank p (fun z => U z.1) (h.liftFin n) Sigma.snd (Num.finIndex Γ n)
  have cmp := bit_eq_num u (ha.liftFin n)
  refine firstFin (p := fun i j =>
    ((board (q i)).rank ((e i).symm j).val).val = ((board (q i)).rank (a i).val).val)
    (Cover.Shown.card h) cmp (fun i => e i (a i)) ?_ ?_
  · intro i
    rw [Equiv.symm_apply_apply]
  intro i j hj eq
  have he := (board (q i)).rank.injective (Fin.ext eq)
  exact hj.ne (congrArg Fin.val ((e i).symm_apply_eq.mp (Subtype.ext he)))

theorem restrict (g : ∀ i, Equiv.Perm (q i).X)
    (hg : Scan.Table Γ (fun i => table (q i) (g i))) (r : ∀ i, Equiv.Perm (Fin (U i).card))
    (agrees : ∀ i j, ((Display.number (q i) (U i)).symm (r i j)).val =
      g i ((Display.number (q i) (U i)).symm j).val) : Scan.Table Γ r := by
  let n := fun i => (U i).card
  let p := fun z : Σ i, Fin (n i) => q z.1
  let e := fun i => Display.number (q i) (U i)
  have u := unrank p (fun z => U z.1) (h.liftFin n) Sigma.snd (Num.finIndex Γ n)
  have v := (hg.liftFin n).apply
    (j := fun z => (board (p z)).rank ((e z.1).symm z.2).val) u
  apply Scan.table (Cover.Shown.card h)
  have h' : Num (Γ.bindFin n) (fun z => ((board (p z)).rank
      ((e z.1).symm (r z.1 z.2)).val).val) := by
    apply v.congr
    intro z
    rw [show ((e z.1).symm (r z.1 z.2)).val = _ from agrees z.1 z.2]
    rw [table,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  exact (rank p (fun z => U z.1) (h.liftFin n) (fun z => (e z.1).symm (r z.1 z.2)) h').congr
    (fun z => congrArg Fin.val ((e z.1).apply_symm_apply _))

theorem mask (g : ∀ i, Equiv.Perm (q i).X)
    (hg : Scan.Table Γ (fun i => table (q i) (g i))) (r : ∀ i, Equiv.Perm (q i).X)
    (inside : ∀ i a, a ∈ U i → r i a = g i a)
    (outside : ∀ i a, a ∉ U i → r i a = a) :
    Scan.Table Γ (fun i => table (q i) (r i)) := by
  let n := fun i => (q i).degree
  have hj := Num.finIndex Γ n
  have bitAt := Cover.Shown.atSlot (A := fun z : Σ i, Fin (n i) => board (q z.1))
    (I := fun z => U z.1) (h.liftFin n) Sigma.snd hj
  have v := (hg.liftFin n).apply (j := Sigma.snd) hj
  apply Scan.table (Cover.Shown.size h)
  apply (bitAt.iteEq (Num.const _ 1) v hj).congr
  intro z
  simp only [bit_eq]
  split
  · rw [table,table,Equiv.permCongr_apply,Equiv.permCongr_apply,inside _ _ ‹_›]
  rw [table,Equiv.permCongr_apply,outside _ _ ‹_›,Equiv.apply_symm_apply]

end GI.RAM.Auxiliary.SingleExponential.Adaptive.DomainWire
