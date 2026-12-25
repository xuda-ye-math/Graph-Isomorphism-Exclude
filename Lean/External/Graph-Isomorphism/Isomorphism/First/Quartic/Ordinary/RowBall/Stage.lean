module

public import Isomorphism.First.Quartic.Ordinary.RowBall.Tags
public import Isomorphism.First.Quartic.Ordinary.RowMarked.Expanded

@[expose] public section

/-!
# Installing a rooted round and its marked expansion

The current representative shifts the target exactly once. The
expanded row is addressed by its part and the selected control row.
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

theorem Data.translateTarget (h : Data Γ t) (c : ∀ b, Fin (n b) → Bool)
    (hc : Word Γ (fun b => List.ofFn (c b))) (g : ∀ b, G b)
    (hg : Scan.Table Γ (fun b => (t b).cover (g b))) :
    Word Γ (fun b => List.ofFn fun j => c b ((t b).S.points.act j (g b))) := by
  have hy := (h.pointAction.element g hg).inv h.pointCount
  apply letters h.pointCount
  apply (letter (f := fun y : Σ b, Fin (n b) => c y.1) (hc.liftFin n)
    (fun y => ((t y.1).S.points.toPerm (g y.1))⁻¹ y.2)
    ((hy.liftFin n).apply (j := Sigma.snd) (Num.finIndex Γ n))).congr
  intro y
  simp only [RightAction.inv_toPerm_apply]

namespace Boundary

open Linked.Input.MovingRows

variable (h : Boundary Γ t A i u c z)
    (hp : ∀ b, GammaHat (d b) (t b).S.points.toPerm.range)
include h

theorem stage :
    Data Γ (fun b => (t b).stageProblem (A b) (i b) (u b) (c b) (z b) (hp b)) :=
  ⟨h.data.parameter,h.data.degree,h.data.topDegree.add h.data.pointCount,h.parts.parts,
    h.data.pointCount,h.current,h.tags,h.numbered hp,h.positions hp,
    h.data.pointAction.along
      (fun b => (t b).S.inclusion (i b) ((t b).groupAt (i b) (z b))) _ h.current,
    h.data.source,h.data.translateTarget c h.target (fun b => (z b).rep.val) h.rep,h.incidence hp⟩

theorem expanded :
    Data Γ (fun b => (mark (A b) (i b) (u b) (c b) (z b) (hp b)).expanded) :=
  (h.stage hp).expanded (M := fun b => mark (A b) (i b) (u b) (c b) (z b) (hp b))
    h.data.rowCount (h.marks hp)

theorem index (p : ∀ b, Fin (l b)) (hr : Num Γ (fun b => (p b).val)) :
    Num Γ (fun b => ((mark (A b) (i b) (u b) (c b) (z b) (hp b)).index (p b)).val) :=
  indexPair p (fun b => Linked.Input.CompactRows.sample (A b) (i b) (u b) (p b))
    h.data.rowCount hr (h.parts.sample i h.root h.radius p hr)

end Boundary
end GI.RAM.Quartic.Focus

