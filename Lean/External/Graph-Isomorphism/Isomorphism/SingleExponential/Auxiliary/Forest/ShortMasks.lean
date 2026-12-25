module

public import GIReduce.Auxiliary.SingleExponential.Forest.ShortMasks
public import GIMachine.First.Direct.Mask.Search
public import GIMachine.Quartic.Affine.Letters.Read
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Listed
public import Isomorphism.SingleExponential.Auxiliary.Replay.TreeWire

@[expose] public section

/-!
# Computing all short-support candidates

Read the letters of each retained mask in their original order. Enumerate
the group of their transpositions in the full numbered action, with
the same exponential counter on every mask.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.ShortRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open First.Affine.Chart GI.Auxiliary.SingleExponential.Forest GI.Position.Batches.Mixed

abbrev table (A : Cover.Board) := A.rank.permCongrHom.toMonoidHom

variable {α : Type} {Γ : Context α} (A : α → Cover.Board)

section Swaps

variable (u : ∀ i, Finset (A i).X) (h : Cover.Shown Γ A u)
include h

theorem count : Num Γ (fun i => ((A i).d.inside (u i)).length) :=
  (Cover.Shown.card h).congr fun _ => (Tables.Subset.Domain.inside_length _ _).symm

theorem entries : Num (Γ.bindFin fun i => ((A i).d.inside (u i)).length)
    (fun z => ((A z.1).rank (((A z.1).d.inside (u z.1)).get z.2)).val) := by
  let n := fun i => ((A i).d.inside (u i)).length
  let l := fun i => ((A i).d.inside (u i)).map fun x => ((A i).rank x).val
  apply (Restrict.get_num (xs := fun z => l z.1) ((Cover.Shown.inside h).liftFin n)
    (i := fun z => z.2.cast (List.length_map _).symm) (Num.finIndex Γ n)).congr
  intro z
  simp only [l,List.get_eq_getElem,List.getElem_map,Fin.val_cast]

theorem row (a : ∀ i, (A i).X) (ha : Num Γ (fun i => ((A i).rank (a i)).val)) :
    PermList Γ (fun i => ((A i).d.inside (u i)).map fun b => table (A i) (Equiv.swap (a i) b)) := by
  let n := fun i => ((A i).d.inside (u i)).length
  apply Atom.Probe.mapTables (l := fun i => (A i).d.inside (u i)) _ (count A u h)
  have t := Direct.Mask.swap (Γ := Γ.bindFin n) (x := fun z => (A z.1).rank (a z.1))
    (y := fun z => (A z.1).rank (((A z.1).d.inside (u z.1)).get z.2))
    ((Cover.Shown.size h).liftFin n) (ha.liftFin n) (entries A u h)
  apply Word.congr t
  intro z
  exact congrArg (Codec.permutation _).put (Equiv.symm_trans_swap_trans _ _ _).symm

theorem swaps : PermList Γ (fun i => (ShortList.swaps (A i).d (u i)).map (table (A i))) := by
  let l := fun i => (A i).d.inside (u i)
  let n := fun i => (l i).length
  have r := row (fun z : Σ i, Fin (n i) => A z.1) (fun z => u z.1) (h.liftFin n)
    (fun z => (l z.1).get z.2) (entries A u h)
  apply Word.congr (Atom.Probe.collect (l := l)
    (fun i a => (l i).map fun b => table (A i) (Equiv.swap a b)) (count A u h) r)
  intro i
  simp only [l,ShortList.swaps,Roster.swaps,List.map_flatMap,List.map_map,Function.comp_def]

end Swaps

theorem cap {n : α → ℕ} (hb : Num Γ (fun i => 2 ^ (n i))) (c : ℕ) :
    Num Γ (fun i => 2 ^ (c * n i)) :=
  (Cap.fixed_power hb c).congr fun _ => by rw [← pow_mul,Nat.mul_comm]

variable (hs : Num Γ (fun i => (A i).n)) (hb : Num Γ (fun i => 2 ^ (A i).n))
include hs hb

theorem masks : Cover.Roster Γ A (fun i => ShortList.masks (A i).d) := by
  have t := Cover.enumerate (A := A) hs hb
  let m := fun i => (A i).all.length
  have k := Cover.Shown.card (Γ := Γ.bindFin m) (A := fun z => A z.1)
    (I := fun z => (A z.1).all.get z.2) (Archive.Visible.entries t)
  apply Archive.Visible.filter t (fun i u => decide (u.card ^ 2 ≤ 9 * (A i).n))
  apply ((k.mul k).iteLe ((Num.const _ 9).mul (hs.liftFin m))
    (Num.const _ 1) (Num.const _ 0)).congr
  intro z
  simp only [bit,decide_eq_true_eq,pow_two]

theorem slice (u : ∀ i, Finset (A i).X) (h : Cover.Shown Γ A u)
    (hm : ∀ i, u i ∈ ShortList.masks (A i).d) :
    PermList Γ (fun i => (ShortList.slice (A i).d (u i)).map (table (A i))) := by
  let f := fun i => table (A i)
  exact Seed.stages (fun i => Service.right (Equiv.Perm (A i).X)) (fun _ => 1) f
    (fun i => ShortList.swaps (A i).d (u i)) hs (cap hb 9) (swaps A u h)
    (fun i => (Service.elements_bound _ _).trans (ShortList.order _ _ (hm i)))
    (Affine.Letters.regular f hs (fun i => (A i).rank.permCongrHom.injective))

theorem candidates :
    PermList Γ (fun i => (ShortList.candidates (A i).d).map (table (A i))) := by
  let l := fun i => ShortList.masks (A i).d
  let n := fun i => (l i).length
  have t := masks A hs hb
  have r := slice (fun z : Σ i, Fin (n i) => A z.1) (hs.liftFin n) (hb.liftFin n)
    (fun z => (l z.1).get z.2) (Archive.Visible.entries t) (fun _ => List.get_mem _ _)
  apply Word.congr (Atom.Probe.collect (l := l)
    (fun i u => (ShortList.slice (A i).d u).map (table (A i))) (Archive.Visible.count t) r)
  intro i
  simp only [l,ShortList.candidates,List.map_flatMap]

end GI.RAM.Auxiliary.SingleExponential.ShortRAM
