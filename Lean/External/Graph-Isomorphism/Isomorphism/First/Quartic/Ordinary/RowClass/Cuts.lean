module

public import Isomorphism.First.Quartic.Ordinary.RowClass.Labels

@[expose] public section

/-!
# Visible cut generators for a window on a quotient

The retained list is given in the faithful top-kernel representation.
Read its point action, restrict each permutation to the requested row,
and use the resulting permutations in the point-stabilizer test.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Faithful GI.Faithful.Linked
open GI.RAM.Quartic.Aligned.Common (both_word same_image earlier)
open GI.RAM.Quartic.Focus (sameIndex square)

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel}
    [∀ i, DecidableEq (p i).G] [∀ i, Finite (p i).G]
    {T : ∀ i, (p i).x.Cuts}

theorem cut_image (x : Panel) (a : Fin x.k) (g : x.x.P.top.ker) :
    x.x.P.value (x.x.P.embedAt a g) = x.x.P.cut a g :=
  Equiv.Perm.ext (x.mark_image a g)

omit [∀ i, Finite (p i).G] in
theorem Known.cut_list (h : Known Γ p) (a : ∀ i, Fin (p i).k)
    (ha : Num Γ (fun i => (a i).val)) (l : ∀ i, List (p i).x.P.top.ker)
    (hl : Shown Γ (fun i => (p i).onKernel) l) :
    PermList Γ (fun i => (l i).map ((p i).x.P.cut (a i))) := by
  let n := fun i => (l i).length
  let f := fun i => ⇑((p i).points.comp (p i).x.P.top.ker.subtype)
  have hv := h.mark_list l hl
  have hn := Atom.Probe.count (l := l) (f := f) hv
  have hg := Atom.Probe.entries (l := l) (f := f) hv h.marks
  have he := (h.liftFin n).clipped (fun j => a j.1) (ha.liftFin n)
    (fun j => (l j.1).get j.2) hg
  apply Atom.Probe.mapTables (l := l) (n := fun i => (p i).n)
    (fun i => (p i).x.P.cut (a i)) hn
  exact Word.congr he fun j => congrArg (Codec.permutation _).put
    ((p j.1).cut_image (a j.1) ((l j.1).get j.2))

structure Cuts (Γ : Formula.Context α) (T : ∀ i, (p i).x.Cuts) : Prop where
  panel : Known Γ p
  values : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ j, Fin (p (e j)).k, Num Δ (fun j => (a j).val) →
      Shown Δ (fun j => (p (e j)).onKernel) (fun j => (T (e j)).generators (a j))

namespace Cuts

variable (h : Cuts Γ T)
include h

theorem weaken {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Cuts Δ (p := fun j => p (e j)) (fun j => T (e j)) := by
  refine ⟨h.panel.weaken inc,?_⟩
  intro γ Θ f nxt
  exact h.values (e := e ∘ f) ⟨nxt.port ∘ inc.port,
    fun i j => (nxt.value _ j).trans (inc.value i _)⟩

theorem liftFin (n : α → ℕ) :
    Cuts (Γ.bindFin n) (p := fun j => p j.1) (fun j => T j.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem list (a : ∀ i, Fin (p i).k) (ha : Num Γ (fun i => (a i).val)) :
    PermList Γ (fun i => ((T i).generators (a i)).map ((p i).x.P.cut (a i))) :=
  h.panel.cut_list a ha _ (h.values (e := id) ⟨id,fun _ _ => rfl⟩ a ha)

end Cuts
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

