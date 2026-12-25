module

public import GIMachine.First.Quartic.Projection.Inflation.Plan.Slice
public import GIMachine.First.Atom.Probe.Lists
public import GIMachine.First.Scan.Columns
public import GIReduce.Bound.Height.Align.Pairs

@[expose] public section

/-!
# Filtering the two columns of a raw correlation

The test for a pair is membership of its quotient in the given
denominator. Both projections use the same test. On failure the
offset is the identity, even on arbitrary malformed correlations.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Filter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Layer

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ} {J : ∀ i, TopBase (d i)}
    (S : ∀ i, Slice (J i)) (hn : Num Γ (fun i => (J i).degree))
    (hs : PermList Γ (fun i => (S i).gens.map (J i).cover.group.subtype))

abbrev atCover {d : ℕ} (J : TopBase d) (u : J.cover.group × J.cover.group) :=
  (J.cover.group.subtype u.1,J.cover.group.subtype u.2)

abbrev Pair (i : α) := (J i).cover.group × (J i).cover.group

include hn hs

theorem agrees (u : ∀ i, Pair (J := J) i)
    (h : Scan.Record Γ (fun i => atCover (J i) (u i))) :
    Num Γ (fun i => bit ((S i).agrees (u i) = true)) := by
  have q : Scan.Table Γ (fun i => (J i).cover.group.subtype ((u i).2 * (u i).1⁻¹)) :=
    h.right.mul (h.left.inv hn) hn
  apply (hs.member q hn).congr
  intro i
  rw [listGroup_map,Subgroup.mem_map_iff_mem (J i).cover.group.subtype_injective,
    (S i).generated,Slice.agrees,(S i).contains_iff]

variable (w : ∀ i, GeneratorCoset (Pair (J := J) i))

theorem shift (h : Scan.Record Γ (fun i => atCover (J i) (w i).rep)) :
    Scan.Table Γ (fun i => (J i).cover.group.subtype ((S i).shift (w i))) := by
  have ht := agrees S hn hs (fun i => (w i).rep) h
  have q := h.right.mul (h.left.inv hn) hn
  apply (Word.iteEq ht (Num.const Γ 1) q (Scan.Table.identity hn)).congr
  intro i
  simp only [bit_eq,Slice.shift]
  split <;> rfl

omit hn hs in
theorem keep {n : α → ℕ} {A : α → Type} (l : ∀ i, List (A i))
    (f : ∀ i, A i → Perm (n i)) (p : ∀ i, A i → Bool)
    (hl : Num Γ (fun i => (l i).length))
    (h : Scan.Table (Γ.bindFin fun i => (l i).length) (fun z => f z.1 ((l z.1).get z.2)))
    (hp : Num (Γ.bindFin fun i => (l i).length)
      (fun z => bit (p z.1 ((l z.1).get z.2) = true))) :
    PermList Γ (fun i => ((l i).filter (p i)).map (f i)) := by
  have ht := Atom.Probe.singleIf (p := fun z => p z.1 ((l z.1).get z.2) = true) h hp
  apply Word.congr (Atom.Probe.collect (l := l)
    (fun i u => if p i u then [f i u] else []) hl ht)
  intro i
  simp only [Atom.Probe.filter_eq]

theorem columns (h : Scan.Batch Γ (fun i => (w i).generators.map (atCover (J i)))) :
    PermList Γ (fun i => ((S i).firstList (w i)).map (J i).cover.group.subtype) ∧
    PermList Γ (fun i => ((S i).secondList (w i)).map (J i).cover.group.subtype) := by
  let l := fun i => (w i).generators
  let k := fun i => (l i).length
  have len : Num Γ k := h.count.congr (fun _ => List.length_map _)
  let j := fun z : Σ i, Fin (k i) => z.2.cast (List.length_map (atCover (J z.1))).symm
  have hr : Scan.Record (Γ.bindFin k)
      (fun z => atCover (J z.1) ((l z.1).get z.2)) := by
    have r := (h.liftFin k).get (hn.liftFin k) (hn.liftFin k) (i := j) (Num.finIndex Γ k)
    simpa only [j,l,List.get_eq_getElem,List.getElem_map,Fin.val_cast] using r
  let p := fun i => (S i).agrees
  have ht := agrees (fun z => S z.1) (hn.liftFin k) (hs.liftFin k)
    (fun z => (l z.1).get z.2) hr
  have h₁ := keep l (fun i u => (J i).cover.group.subtype u.1) p len hr.left ht
  have h₂ := keep l (fun i u => (J i).cover.group.subtype u.2) p len hr.right ht
  constructor
  · apply Word.congr (h₁.compressed hn)
    intro i
    simp only [Slice.firstList,First.Quartic.Inflation.Plan.reduce_map,List.map_map,
      Function.comp_def,l,p,Slice.pairs]
  · apply Word.congr (h₂.compressed hn)
    intro i
    simp only [Slice.secondList,First.Quartic.Inflation.Plan.reduce_map,List.map_map,
      Function.comp_def,l,p,Slice.pairs]

end GI.Quartic.OrdinaryRAM.Regular.Rows.Filter
