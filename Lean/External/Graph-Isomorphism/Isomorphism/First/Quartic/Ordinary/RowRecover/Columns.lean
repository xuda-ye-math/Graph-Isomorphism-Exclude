module

public import GIMachine.First.Atom.Lift.Result
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIMachine.Quartic.RowRecover.Matrix
public import GIMachine.Quartic.RowDiagonal.Intake
public import Isomorphism.First.Quartic.Ordinary.RowReturn.Pull

@[expose] public section

/-!
# Changing the action of a visible row

A faithful action on the generators determines the image of every
element in any second action on the same group. Changing the action
of a reply keeps the tag, generator order and representative intact.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked

variable {α : Type} {Γ : Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ a, Group (G a)] [∀ a, Group (Q a)]
    {R : ∀ a, Numbered (d a) (m a) (G a)}
    {v : ∀ a, G a →* Perm (s a)}

structure Column (Γ : Context α) (R : ∀ a, Numbered (d a) (m a) (G a))
    (v : ∀ a, G a →* Perm (s a)) : Prop where
  degree : Num Γ m
  size : Num Γ s
  source : PermList Γ (fun a => (R a).gens.map (R a).action)
  image : PermList Γ (fun a => (R a).gens.map (v a))

namespace Column

variable (h : Column Γ R v)
include h

theorem pull {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ k b, Δ.val (r k) b = Γ.val k (e b)) :
    Column Δ (fun b => R (e b)) (fun b => v (e b)) :=
  ⟨h.degree.pull e r he,h.size.pull e r he,Word.pull h.source e r he,Word.pull h.image e r he⟩

theorem liftFin (l : α → ℕ) :
    Column (Γ.bindFin l) (fun a => R a.1) (fun a => v a.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem transfer (l : ∀ a, List (G a))
    (hl : PermList Γ (fun a => (l a).map (R a).action)) :
    PermList Γ (fun a => (l a).map (v a)) :=
  Atom.Lift.transfer (fun a => (R a).action) v (fun a => (R a).injective)
    (fun a => (R a).gens) l (fun a => (R a).generated) h.degree h.size h.source h.image hl

theorem element (g : ∀ a, G a)
    (hg : Scan.Table Γ (fun a => (R a).action (g a))) :
    Scan.Table Γ (fun a => v a (g a)) := by
  have hl := h.transfer (fun a => [g a]) ((PermList.empty m).cons hg)
  exact hl.get h.size (i := fun _ => ⟨0,Nat.zero_lt_succ _⟩) (Num.const _ 0)

theorem change (z : ∀ a, Answer (G a))
    (hz : Word Γ (fun a => QuarticJoined.reply (R a) (z a))) :
    Word Γ (fun a => Solvable.reply (v a) (z a)) := by
  let u := fun a => (R a).action
  obtain ⟨hl,hg⟩ := Solvable.parts u z h.degree hz
  exact Solvable.assemble v z (Solvable.absent u z hz)
    (h.transfer (fun a => Solvable.generators (z a)) hl)
    (h.element (fun a => Solvable.representative (z a)) hg)

end Column

namespace Data

variable {t : ∀ a, Input (d a) (m a) (s a) (k a) (n a) (G a) (Q a)}
    (h : Data Γ t)
include h

theorem quotient : Column Γ (fun a => (t a).coverNumbered)
    (fun a => (t a).numbered.action.comp (t a).S.top) :=
  ⟨h.degree,h.topDegree,h.cover,h.top⟩

theorem pointAction : Column Γ (fun a => (t a).coverNumbered)
    (fun a => (t a).S.points.toPerm) :=
  ⟨h.degree,h.pointCount,h.cover,h.points⟩

theorem rowAction : Column Γ (fun a => (t a).numbered)
    (fun a => (t a).S.rows.toPerm) :=
  ⟨h.topDegree,h.rowCount,h.numbered,h.rows⟩

theorem projected (z : ∀ a, Answer (G a))
    (hz : Word Γ (fun a => QuarticJoined.reply (t a).coverNumbered (z a))) :
    Word Γ (fun a => QuarticJoined.reply (t a).numbered
      (Tables.shrink (t a).numbered ((z a).map (GeneratorCoset.project (t a).S.top)))) := by
  apply GI.Quartic.OrdinaryRAM.Regular.Rows.Paired.shorten
    (fun a => (t a).numbered) _ h.topDegree
  exact GI.Quartic.OrdinaryRAM.Regular.Rows.Paired.project (fun a => (t a).numbered.action)
    (fun a => (t a).S.top) (fun a => (t a).numbered.action.comp (t a).S.top)
    z (fun _ => rfl) (h.quotient.change z hz)

end Data
end GI.RAM.Quartic.Focus

