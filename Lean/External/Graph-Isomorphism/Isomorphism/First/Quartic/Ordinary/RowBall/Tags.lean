module

public import Isomorphism.First.Quartic.Ordinary.RowBall.Boundary

@[expose] public section

/-!
# The two actions of a root tag

Both actions are evaluated on the current generators in their given
order. The first action reads the old quotient. The second reads the
point permutation on the root fiber and fixes the other points.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked
open GI.Faithful.Ordinary

variable {α : Type} {Γ : Context α} {d m s k n a l : α → ℕ}
    {G Q : α → Type} [∀ b, Group (G b)] [∀ b, Group (Q b)]
    {t : ∀ b, Linked.Input (d b) (m b) (s b) (k b) (n b) (G b) (Q b)}
    {A : ∀ b, Parts (t b).S.rows (Fin (l b))}
    {i : ∀ b, Fin (k b)} {u : α → ℕ} {c : ∀ b, Fin (n b) → Bool}
    {z : ∀ b, GeneratorCoset ((t b).S.isotropy (i b))}

theorem Column.along {R : ∀ b, Numbered (d b) (m b) (G b)}
    {v : ∀ b, G b →* Perm (s b)} {H : α → Type} [∀ b, Group (H b)] (h : Column Γ R v)
    (j : ∀ b, H b →* G b) (l : ∀ b, List (H b))
    (hl : PermList Γ (fun b => (l b).map ((R b).action.comp (j b)))) :
    PermList Γ (fun b => (l b).map ((v b).comp (j b))) := by
  have hm : PermList Γ (fun b => ((l b).map (j b)).map (R b).action) := by
    apply Word.congr hl
    intro b
    simp only [List.map_map]
    rfl
  apply Word.congr (h.transfer _ hm)
  intro b
  simp only [List.map_map]
  rfl

namespace Boundary

open Linked.Input.MovingRows

variable (h : Boundary Γ t A i u c z)
    (hp : ∀ b, GammaHat (d b) (t b).S.points.toPerm.range)
include h

theorem current :
    PermList Γ (fun b => ((t b).current (i b) (z b)).map ((t b).cover.comp
      ((t b).S.inclusion (i b) ((t b).groupAt (i b) (z b))))) := by
  apply Word.congr h.gens
  intro b
  have he : ((t b).current (i b) (z b)).map ((t b).groupAt (i b) (z b)).subtype =
      (z b).generators := Service.liftList_map _ _ le_rfl
  simp only [← he,List.map_map]
  rfl

theorem originalTop :
    PermList Γ (fun b => ((t b).current (i b) (z b)).map
      ((t b).numbered.action.comp (original (i b) (z b)))) :=
  h.data.quotient.along
    (fun b => (t b).S.inclusion (i b) ((t b).groupAt (i b) (z b))) _ h.current

theorem focused :
    PermList Γ (fun b => ((t b).current (i b) (z b)).map
      (((t b).S.focused (i b)).toPerm.comp ((t b).groupAt (i b) (z b)).subtype)) := by
  let l := fun b => (t b).current (i b) (z b)
  let v := fun b (g : (t b).groupAt (i b) (z b)) => (t b).cover g.val.val
  let w := fun b => (l b).length
  apply Atom.Probe.mapTables (l := l)
    (fun b => ((t b).S.focused (i b)).toPerm.comp ((t b).groupAt (i b) (z b)).subtype)
    (h.current.count.congr fun _ => List.length_map _)
  exact (h.data.liftFin w).focused (fun y => i y.1) (h.root.liftFin w)
    (fun y => ((l y.1).get y.2).val) (Atom.Probe.entries (l := l) (f := v) h.current h.data.degree)

theorem tags :
    PermList Γ (fun b => ((t b).current (i b) (z b)).map
      (((t b).tagAction (i b) (z b)).comp (Linked.Input.CompactRows.tagMap (t b) (i b) (z b)))) :=
  pairList (fun b => (t b).numbered.action.comp (original (i b) (z b)))
    (fun b => ((t b).S.focused (i b)).toPerm.comp ((t b).groupAt (i b) (z b)).subtype)
    (fun b => (t b).current (i b) (z b)) h.data.topDegree h.data.pointCount
    h.originalTop h.focused

theorem numbered :
    PermList Γ (fun b => ((t b).markedNumber (i b) (z b) (hp b)).gens.map
      ((t b).tagAction (i b) (z b))) := by
  apply Word.congr h.tags
  intro b
  simp only [Linked.Input.markedNumber,List.map_map]
  rfl

theorem positions :
    PermList Γ (fun b => ((t b).markedNumber (i b) (z b) (hp b)).gens.map
      ((A b).action.comap ((t b).S.forgetRoot (i b) ((t b).groupAt (i b) (z b)))).toPerm) := by
  have hc : Column Γ (fun b => (t b).numbered) (fun b => (A b).action.toPerm) :=
    ⟨h.data.topDegree,h.parts.parts,h.data.numbered,h.action⟩
  apply Word.congr (hc.along (fun b => original (i b) (z b)) _ h.originalTop)
  intro b
  simp only [Linked.Input.markedNumber,List.map_map]
  rfl

theorem marks :
    PermList Γ (fun b => ((t b).markedNumber (i b) (z b) (hp b)).gens.map
      (mark (A b) (i b) (u b) (c b) (z b) (hp b)).action.toPerm) := by
  apply Word.congr (h.data.rowAction.along (fun b => original (i b) (z b)) _ h.originalTop)
  intro b
  simp only [Linked.Input.markedNumber,List.map_map]
  rfl

end Boundary
end GI.RAM.Quartic.Focus

