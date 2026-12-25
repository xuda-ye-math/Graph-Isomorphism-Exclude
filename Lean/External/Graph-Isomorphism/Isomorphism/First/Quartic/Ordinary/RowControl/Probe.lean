module

public import Isomorphism.First.Quartic.Ordinary.RowControl.Tag
public import Isomorphism.First.Quartic.Ordinary.RowFocus.Stage

@[expose] public section

/-!
# The two-row control of a marked comparison

The expanded stabilizer lies in the stabilizers of both the original
root and the selected row. Its faithful generator list can therefore
be read twice, once in each control action. Concatenation gives the
local column and the old top gives the ordinary column.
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

namespace Boundary

open Linked.Input.MovingRows
open GI.Quartic.OrdinaryRAM.TableLocal GI.Faithful.Ordinary.Table.Local

variable {C : ∀ b, (t b).MovingRows (a b)}
variable (h : Boundary Γ t A i u c z)
    (hp : ∀ b, GammaHat (d b) (t b).S.points.toPerm.range)
include h
variable (hc : Control Γ t C)
variable (L : ∀ b, Linkage (S := (t b).S) (A b) (t b).source)
    (hz : ∀ b, (t b).screen (A b) (i b) (u b) (z b) = true)
include hc

theorem probe (p : ∀ b, Fin (l b)) (hr : Num Γ (fun b => (p b).val)) :
    Probe Γ (fun b => (mark (A b) (i b) (u b) (c b) (z b) (hp b)).expanded)
      (fun b => (mark (A b) (i b) (u b) (c b) (z b) (hp b)).index (p b))
      (fun b => ((C b).marked (A b) (i b) (u b) (c b) (z b) (hp b) (L b) (hz b)).probe (p b)) := by
  let M := fun b => mark (A b) (i b) (u b) (c b) (z b) (hp b)
  let Ls := fun b => (M b).expanded.subgroupGens ((M b).index (p b))
  let j := fun b => Linked.Input.CompactRows.sample (A b) (i b) (u b) (p b)
  let e := fun b => Linked.Input.MovingRows.first (A b) (i b) (u b) (c b) (z b) (hp b) (p b)
  let f := fun b => Linked.Input.MovingRows.second (A b) (i b) (u b) (c b) (z b) (hp b) (p b)
  have hj := h.parts.sample i h.root h.radius p hr
  have hv := h.index hp p hr
  have hw := (h.expanded hp).subgroupGens (fun b => (M b).index (p b)) hv
  have hi := hc.degree i h.root
  have hs := hc.degree j hj
  refine ⟨h.expanded hp,hv,h.data.topDegree,hi.add hs,?_,?_⟩
  · exact h.data.quotient.along
      (fun b => ((t b).S.isotropy (i b)).subtype.comp (e b)) Ls hw
  exact pairList (fun b => ((C b).action (i b)).comp (e b))
    (fun b => ((C b).action (j b)).comp (f b)) Ls hi hs
    (hc.list h.data i h.root e Ls hw) (hc.list h.data j hj f Ls hw)

open GI.Quartic.OrdinaryRAM.Regular.RowFocus

theorem markedData :
    MarkedData Γ (fun b => (t b).stageProblem (A b) (i b) (u b) (c b) (z b) (hp b))
      (fun b => (C b).marked (A b) (i b) (u b) (c b) (z b) (hp b) (L b) (hz b)) := by
  refine ⟨h.stage hp,h.data.rowCount,h.split hp hc,?_⟩
  intro β Δ e sub p hr
  exact (h.pull e sub.port sub.value).probe (fun b => hp (e b))
    (hc.pull e sub.port sub.value) (fun b => L (e b)) (fun b => hz (e b)) p hr

end Boundary
end GI.RAM.Quartic.Focus

