module

public import GIMachine.First.Affine.Chart.Locate.Support
public import GIMachine.First.Atom.Extract.Terminal
public import GIMachine.First.Atom.Pointwise.Roster
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Choosing the moved point in the prescribed order

Find the first nonidentity generator in the input list. Test the points
in their original order and recover the number of the first point moved
by this generator. Both choices agree with the abstract search.
-/

namespace GI.RAM.First.Affine.Chart.Locate.Subgroup

open Formula Image Atom GI.Service GI.Tables.Fixed.Recognition

theorem moved_find (v : View) [Nontrivial v.G] (s : List v.G) (hs : listGroup s = ⊤) :
    (v.D.points.find? fun x => decide (v.D.ρ.act x (nonidentity s (hs ▸ top_ne_bot)).val ≠ x)) =
      some (moved v.D s hs).val := by
  unfold moved
  refine pick_find v.D.points _ ?_
  by_contra! h
  exact (nonidentity s (hs ▸ top_ne_bot)).property (v.D.ρ.eq_of_act_eq v.D.faithful fun x =>
    (h x (v.D.covers x)).trans (v.D.ρ.act_one x).symm)

variable {α : Type} {Γ : Context α} (v : α → View) [∀ a, Nontrivial (v a).G]
  (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)

theorem moved_num (hn : Num Γ (fun a => (v a).n))
    (h : PermList Γ (fun a => (s a).map (v a).act)) :
    Num Γ (fun a => ((v a).e (moved (v a).D (s a) (hs a)).val).val) := by
  let g := fun a => (nonidentity (s a) (hs a ▸ top_ne_bot)).val
  let l := fun a => (v a).D.points
  let k := fun a => (l a).length
  let p := fun a (x : (v a).X) => decide ((v a).D.ρ.act x (g a) ≠ x)
  let u := fun z : Σ a, Fin (k a) => v z.1
  let x := fun z : Σ a, Fin (k a) => (l z.1).get z.2
  have hg := nonidentity_word v s (fun a => hs a ▸ top_ne_bot) hn h
  have points := Pointwise.all_points v hn
  have hl := Pointwise.count_num v l points
  have hx := Pointwise.get_num u (fun z => l z.1) Sigma.snd (points.liftFin k)
    (Num.finIndex Γ k)
  have hy := Probe.move u x (fun z => g z.1) (hn.liftFin k) hx (hg.liftFin k)
  have hp : Num (Γ.bindFin k) (fun z => bit (p z.1 (x z) = true)) := by
    apply (hy.iteEq hx (Num.const _ 0) (Num.const _ 1)).congr
    intro z
    simp only [p,u,x,Fin.val_inj,Equiv.apply_eq_iff_eq,decide_eq_true_eq]
    split
    · exact (bit_false (not_not.mpr ‹_›)).symm
    · exact (bit_true ‹_›).symm
  obtain ⟨i,hi,he⟩ := find_some (l := l) (q := p) hl hp
    (fun a => moved_find (v a) (s a) (hs a))
  apply (Pointwise.get_num v l i points hi).congr
  intro a
  rw [he]

end GI.RAM.First.Affine.Chart.Locate.Subgroup
