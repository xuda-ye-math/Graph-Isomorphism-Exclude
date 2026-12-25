module

public import GIMachine.First.Maximal.Numbering

@[expose] public section

/-!
# Exact maximal quotients for the atom procedure

The input variables are the visible numerical permutations. The
machine computes the class count and each zero-based class index
of the recursive ordered domain without access to a quotient oracle.
-/

noncomputable section

namespace GI.RAM.First.Atom.Maximal

open Formula GI.Service

theorem agrees (v : View) (x : v.X) (g : v.G) :
    v.e (v.D.ρ.act x g) = (RightAction.ofPerm v.act).act (v.e x) g := by
  rw [RightAction.ofPerm_act,← map_inv,v.agrees,map_inv,v.D.ρ.inv_toPerm_apply]

theorem search_iff (v : View) [Nontrivial v.X] (s : List v.G) (hs : listGroup s = ⊤)
    (x y : Fin v.n) :
    (x,y) ∈ GI.Blocks.search (RightAction.ofPerm v.act) (List.finRange v.n) s ↔
      numbered v (v.D.blocks s hs) x y := by
  have h := First.Maximal.Same.search s v.order (agrees v) (v.e.symm x) (v.e.symm y)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
  exact h.symm

theorem compute {α : Type} {Γ : Context α} (v : α → View) [∀ a, Nontrivial (v a).X]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (hn : Num Γ (fun a => (v a).n)) (hg : Image.PermList Γ (fun a => (s a).map (v a).act)) :
    Num Γ (fun a => Fintype.card (Quotient ((v a).D.blocks (s a) (hs a)).r)) ∧
    Word Γ (fun a => fields ((v a).D.points.map fun y =>
      ((v a).D.blocks (s a) (hs a)).points.idxOf (Quotient.mk _ y))) := by
  let P := fun a => (v a).D.blocks (s a) (hs a)
  obtain ⟨hc,hi⟩ := First.Maximal.parts v s (fun a => numbered (v a) (P a))
    (fun a => search_iff (v a) (s a) (hs a)) hn hg
  exact ⟨hc.congr (fun a => (labels (v a) (P a)).1),
    hi.congr (fun a => congrArg fields (labels (v a) (P a)).2)⟩

end GI.RAM.First.Atom.Maximal
