module

public import GIMachine.Quartic.Aligned.Joined.KernelWord

@[expose] public section

/-!
# Computing the independent closure in its original generator order

For every kernel generator the old top is the identity. Keep the
chosen row of its marked action and fix all other points. The result
is the actual embedded action, not just a generating set of the same
subgroup. The list of original generators is appended last.
-/

noncomputable section

namespace GI.RAM.QuarticJoined

open Formula First First.Image GI.Faithful GI.Faithful.Linked

namespace Layout

variable (D : Layout)

open GI.RAM.Quartic.Aligned.Common

variable (z : D.Coset)

abbrev act := (D.C z).projection

def patch (i : Fin D.k) (g : D.R z) :=
  (D.act z).value ((D.act z).embedAt i g)

def patched (i : Fin D.k) (g : D.R z) :=
  (D.C z).presented.permutation ((D.act z).embedAt i g)

theorem patch_apply (i : Fin D.k) (g : D.R z) (j : Fin D.n) :
    D.patch z i g j = if D.owner j = i.val then (D.act z).points g.val j else j := by
  let P := D.act z
  split
  · exact P.patch_inside i (P.prior g) (Fin.ext ‹_›)
  rename_i h
  exact P.patch_outside i (P.prior g) (fun e => h (congrArg Fin.val e))

theorem root_table (g : D.R z) : D.parent z g.val =
    Factor.encodeColumn D.s D.n (1,(D.act z).points g.val) := by
  have e := Decoder.sum_eq ((D.topAction z) (D.project z g.val),(D.act z).points g.val)
  have h : D.project z g.val = 1 := g.property
  refine e.trans ?_
  rw [h,map_one]

theorem patch_table (i : Fin D.k) (g : D.R z) : D.patched z i g =
    Factor.encodeColumn D.s D.n (1,D.patch z i g) := by
  have e := Decoder.sum_eq ((D.topAction z) 1,D.patch z i g)
  refine e.trans ?_
  rw [map_one]

def part (i : Fin D.k) := (D.roots z).map (D.patched z i)

theorem total_eq : D.total z = (List.finRange D.k).flatMap (D.part z) ++ D.genes z := by
  simp only [total,Presented.complete,Presented.pieces,Presented.partList,Presented.lifts,
    List.map_append,List.map_flatMap,List.map_map]
  rfl

variable {α : Type} {Γ : Context α} (L : α → Layout) (q : ∀ a, (L a).Coset)
    (hs : Num Γ (fun a => (L a).s)) (hn : Num Γ (fun a => (L a).n))

variable (ho : Word Γ (fun a => (Codec.nat.vector (L a).n).put (L a).owner))

include hs hn ho

theorem patched_word (i : ∀ a, Fin (L a).k) (g : ∀ a, (L a).R (q a))
    (hi : Num Γ (fun a => (i a).val))
    (hg : Scan.Table Γ (fun a => (L a).parent (q a) (g a).val)) :
    Scan.Table Γ (fun a => (L a).patched (q a) (i a) (g a)) := by
  have h := Word.congr hg (fun a => congrArg (Codec.permutation (L a).t).put
    ((L a).root_table (q a) (g a)))
  have hp := patch_word (owner := fun a => (L a).owner)
    (t := fun _ => 1) (p := fun a => ((L a).act (q a)).points (g a).val)
    (r := fun a => (L a).patch (q a) (i a) (g a))
    hs hn hi ho h (fun a => (L a).patch_apply (q a) (i a) (g a))
  exact Word.congr hp (fun a => congrArg (Codec.permutation (L a).t).put
    ((L a).patch_table (q a) (i a) (g a)).symm)

theorem part_word (i : ∀ a, Fin (L a).k) (hi : Num Γ (fun a => (i a).val))
    (h : PermList Γ (fun a => (L a).rows (q a))) :
    PermList Γ (fun a => (L a).part (q a) (i a)) := by
  let roots := fun a => (L a).roots (q a)
  let act := fun a g => (L a).parent (q a) (g : (L a).R (q a)).val
  let count := fun a => (roots a).length
  apply Atom.Probe.mapTables (n := fun a => (L a).t) (l := roots) (fun a => (L a).patched (q a) (i a))
    (Atom.Probe.count (l := roots) (f := act) h)
  exact patched_word (Γ := Γ.bindFin count) (fun z => L z.1) (fun z => q z.1)
    (hs.liftFin count) (hn.liftFin count) (ho.liftFin count)
    (fun z => i z.1) (fun z => (roots z.1).get z.2) (hi.liftFin count)
    (Atom.Probe.entries (l := roots) (f := act) h (hs.add hn))

theorem total_word (hk : Num Γ (fun a => (L a).k))
    (h : PermList Γ (fun a => (L a).genes (q a))) :
    PermList Γ (fun a => (L a).total (q a)) := by
  let rows := fun a => List.finRange (L a).k
  let count := fun a => (rows a).length
  let ix := fun z : Σ a, Fin (count a) => (rows z.1).get z.2
  have hx : Num (Γ.bindFin count) (fun z => (ix z).val) := by
    apply (Num.finIndex Γ count).congr
    intro z
    simp only [ix,rows,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  have parts := Atom.Probe.collect (n := fun a => (L a).t) (l := rows) (fun a => (L a).part (q a))
    (hk.congr (fun _ => List.length_finRange.symm))
    (part_word (Γ := Γ.bindFin count) (fun z => L z.1) (fun z => q z.1)
      (hs.liftFin count) (hn.liftFin count) (ho.liftFin count)
      ix hx ((rows_word L q hs hn h).liftFin count))
  exact Word.congr (parts.append h) fun a => congrArg (Codec.permutation (L a).t).list.put
    ((L a).total_eq (q a)).symm

end Layout
end GI.RAM.QuarticJoined
