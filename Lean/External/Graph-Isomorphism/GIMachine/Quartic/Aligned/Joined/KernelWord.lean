module

public import GIMachine.Quartic.Aligned.Joined.Kernel

@[expose] public section

/-!
# Computing the ordered top kernel on the register machine

All formulas operate on lists of permutation tables. A second copy of
the top column is used while computing its pointwise stabilizer. The
column is then removed, leaving the original full-width action.
-/

noncomputable section

namespace GI.RAM.QuarticJoined

open Formula First First.Image GI.Faithful GI.Faithful.Linked

namespace Layout

variable (D : Layout)

variable {α : Type} {Γ : Context α} (L : α → Layout) (z : ∀ a, (L a).Coset)
    (hs : Num Γ (fun a => (L a).s)) (hn : Num Γ (fun a => (L a).n))

private theorem right_table {s : α → ℕ} {y : ∀ a, Perm (s a)}
    {w : ∀ a, Perm (s a+s a)} (ht : Num Γ s) (hw : Scan.Table Γ w)
    (hr : ∀ a j, w a (Fin.natAdd (s a) j) = Fin.natAdd (s a) (y a j)) : Scan.Table Γ y := by
  have index : Num (Γ.bindFin s) (fun b => (Fin.natAdd (s b.1) b.2).val) :=
    (ht.liftFin s).add (Num.finIndex Γ s)
  have h := (hw.liftFin s).apply (j := fun b => Fin.natAdd (s b.1) b.2) index
  apply Scan.table ht
  apply (h.sub (ht.liftFin s)).congr
  intro b
  simp only [hr,Fin.val_natAdd,Nat.add_sub_cancel_left]

private theorem right_list {s : α → ℕ} {B : α → Type} (l : ∀ a, List (B a))
    (y : ∀ a, B a → Perm (s a)) (w : ∀ a, B a → Perm (s a+s a))
    (ht : Num Γ s) (hw : PermList Γ (fun a => (l a).map (w a)))
    (hr : ∀ a g j, w a g (Fin.natAdd (s a) j) = Fin.natAdd (s a) (y a g j)) :
    PermList Γ (fun a => (l a).map (y a)) := by
  let count := fun a => (l a).length
  apply Atom.Probe.mapTables (l := l) y (Atom.Probe.count (l := l) (f := w) hw)
  exact right_table (ht.liftFin count)
    (Atom.Probe.entries (l := l) (f := w) hw (ht.add ht))
    (fun b => hr b.1 ((l b.1).get b.2))

include hs hn

theorem genes_word
    (hz : PermList Γ (fun a => ((L a).seen (z a)).generators)) :
    PermList Γ (fun a => (L a).genes (z a)) := by
  have h := right_list (fun a => (z a).generators)
    (fun a => (L a).back) (fun a => (L a).M.action) (hs.add hn) hz
    (fun a g => Lift.right ((L a).pair g))
  exact Word.congr h fun a => congrArg (Codec.permutation (L a).t).list.put
    ((L a).genes_back (z a)).symm

theorem domain_word (hg : PermList Γ (fun a => (L a).genes (z a))) :
    Factor.Packed Γ (fun a => (L a).domain (z a)) := by
  let rows := fun a => (L a).input (z a)
  let act := fun a => ⇑((L a).parent (z a))
  let top := fun a => ⇑(((L a).topAction (z a)).comp ((L a).project (z a)))
  let full := fun a g => Factor.encodeColumn (L a).t (L a).s ((L a).column (z a) g)
  have ht := hs.add hn
  have htop := Atom.Pointwise.left_list rows top act hs hn hg
    (fun a => (L a).read_top (z a))
  have cols := Atom.Pointwise.join_list rows act full top ht hs hg htop
    (fun _ _ => Factor.left _) (fun _ _ => Factor.right _)
  apply Word.congr cols
  intro a
  simp only [domain,List.map_map]
  rfl

theorem rows_word (hg : PermList Γ (fun a => (L a).genes (z a))) :
    PermList Γ (fun a => (L a).rows (z a)) := by
  have ht := hs.add hn
  have h := Factor.kernel_word ht hs (domain_word L z hs hn hg)
  have hx : Factor.Packed Γ (fun a => (L a).cuts (z a)) := by
    apply Word.congr h
    intro a
    simp only [(L a).kernel_eq]
  let full := fun a g => Factor.encodeColumn (L a).t (L a).s ((L a).column (z a) g)
  have hc : PermList Γ (fun a => ((L a).raw (z a)).map (full a)) := by
    apply Word.congr hx
    intro a
    simp only [cuts,List.map_map]
    rfl
  have e := Atom.Pointwise.left_list (fun a => (L a).raw (z a))
    (fun a => (L a).parent (z a)) full ht hs hc (fun _ _ => Factor.left _)
  exact Word.congr e fun a => congrArg (Codec.permutation (L a).t).list.put
    ((L a).kernel_rows (z a)).symm

end Layout
end GI.RAM.QuarticJoined
