module

public import Isomorphism.First.Quartic.Ordinary.RowControl.Split

@[expose] public section

/-!
# Choosing the split for a root tag

The control action is used exactly when its degree fits. Otherwise
the tag itself is the local action, with a trivial top of degree zero.
The test is performed before reading either pair of columns.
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

theorem localTag (C : ∀ b, (t b).MovingRows (a b))
    (large : ∀ b, ¬(C b).degree (i b) ≤ s b+n b) :
    Given Γ (fun b => (t b).markedNumber (i b) (z b) (hp b))
      (fun b => ((C b).tagFit (i b) (z b) (hp b)).split) := by
  let R := fun b => (t b).markedNumber (i b) (z b) (hp b)
  have e : (fun b => ((C b).tagFit (i b) (z b) (hp b)).split) =
      (fun b => Split.allLocal (R b) (R b).action (R b).injective le_rfl) := by
    funext b
    rw [tagFit,dite_eq_right (large b)]
    rfl
  rw [e]
  exact Given.allLocal R (h.data.topDegree.add h.data.pointCount) (h.numbered hp)

include hc

theorem pairedTag (small : ∀ b, (C b).degree (i b) ≤ s b+n b) :
    Given Γ (fun b => (t b).markedNumber (i b) (z b) (hp b))
      (fun b => ((C b).tagFit (i b) (z b) (hp b)).split) := by
  let R := fun b => (t b).markedNumber (i b) (z b) (hp b)
  let v := fun b => ((t b).groupAt (i b) (z b)).subtype
  let e := fun b => Linked.Input.CompactRows.tagMap (t b) (i b) (z b)
  let pick := fun b => (Linked.Input.CompactRows.tagLifts (t b) (i b) (z b)).pick
  let he := fun b => Linked.Input.CompactRows.rightInverse (i b) (z b)
  let f := fun b => (t b).numbered.action.comp (original (i b) (z b))
  let g := fun b => ((C b).action (i b)).comp (v b)
  let hk := fun b => (C b).tag_kernel (i b) (z b)
  let hu := fun b => Nat.le_add_right (s b) (n b)
  have ha : ∀ b, (C b).degree (i b) ≤ 4*a b :=
    fun b => ((C b).small (i b)).trans (Nat.mul_le_mul_right _ (by decide))
  have hb := fun b => image_bound (t b).numbered (original (i b) (z b))
  have hs : (fun b => ((C b).tagFit (i b) (z b) (hp b)).split) =
      (fun b => (descend (R b) (e b) (pick b) (he b) (f b) (g b) (hk b)
        (hu b) (small b) (ha b) (hb b)).split) := by
    funext b
    rw [tagFit,dite_eq_left (small b)]
  rw [hs]
  let l := fun b => (t b).current (i b) (z b)
  exact splitDescend R e pick he f g hk hu small ha hb l (fun _ => rfl)
    h.data.topDegree (hc.degree i h.root) h.originalTop
    (hc.list h.data i h.root v l h.current)

theorem split :
    Given Γ (fun b => (t b).markedNumber (i b) (z b) (hp b))
      (fun b => ((C b).tagFit (i b) (z b) (hp b)).split) := by
  let P := fun b => (C b).degree (i b) ≤ s b+n b
  have test : Num Γ (fun b => bit (P b)) := by
    apply ((hc.degree i h.root).iteLe (h.data.topDegree.add h.data.pointCount)
      (Num.const _ 1) (Num.const _ 0)).congr
    intro b
    split
    · exact (bit_true ‹_›).symm
    exact (bit_false ‹_›).symm
  apply splitCases test
  · let j := @Subtype.val α P
    exact (h.pull j id (fun _ _ => rfl)).pairedTag (fun b => hp b.val)
      (hc.pull j id (fun _ _ => rfl)) (fun b => b.property)
  let j := @Subtype.val α (fun b => ¬P b)
  exact (h.pull j id (fun _ _ => rfl)).localTag (fun b => hp b.val)
    (fun b => C b.val) (fun b => b.property)

end Boundary
end GI.RAM.Quartic.Focus

