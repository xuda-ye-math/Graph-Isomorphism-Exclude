module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Location

@[expose] public section

/-!
# Wreath coordinates of the stabilizer action

A local position is expanded to a factor row, acted on in the leaf,
then located back in the same orbit. The two transporters use the
specified representative of that orbit as their common starting point.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Source

variable (u : Source) (a : u.Orbit)

abbrev ref := u.w.orbitRep u.s.gamma a
abbrev action := u.w.positionAction u.s.gamma a
abbrev target (j : u.Position a) (g : u.stab a) := (u.action a).act j g
abbrev route (j : u.Position a) (g : u.stab a) := u.w.route (u.ref a) j.val g.val

theorem moved_eq (j : u.Position a) (g : u.stab a) :
    u.w.rowAction.act (u.row a j) g.val = u.row a (u.target a j g) :=
  u.w.row_move _ _

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (j : ∀ i, (u i).Position (a i)) (hj : Num Γ (fun i => ((u i).row (a i) (j i)).val))
    (g : ∀ i, (u i).stab (a i)) (hg : Scan.Table Γ (fun i => (u i).embed (a i) (g i)))

include hj hg in
theorem targetRow :
    Num Γ (fun i => ((u i).row (a i) ((u i).target (a i) (j i) (g i))).val) := by
  apply (h.seed.moved (fun i => (u i).row (a i) (j i)) hj
    (fun i => (g i).val) hg).congr
  intro i
  exact congrArg Fin.val ((u i).moved_eq (a i) (j i) (g i))

include hj ha

include hg in
theorem move :
    Num Γ (fun i => ((u i).rank (a i) ((u i).target (a i) (j i) (g i))).val) :=
  h.rank a ha _ (h.targetRow a j hj g hg)

theorem transport :
    Scan.Table Γ (fun i => Jobs.cover (u i).N
      ((u i).w.send ((u i).ref (a i)) (j i).val)) := by
  have ht := h.seed.position (fun i => (u i).row (a i) (j i)) hj
  apply Word.congr (((h.rep a ha).inv h.seed.degree).mul ht h.seed.degree)
  intro i
  simp only [Source.row,Source.ref,Equiv.symm_apply_apply,GI.Vector.Affine.Job.Seed.send,
    map_mul,map_inv]

include hg

theorem route :
    Scan.Table Γ (fun i => Jobs.cover (u i).N ((u i).route (a i) (j i) (g i)).val) := by
  have hl := h.transport a ha j hj
  have hr := h.transport a ha (fun i => (u i).target (a i) (j i) (g i))
    (h.targetRow a j hj g hg)
  apply Word.congr ((hl.mul hg h.seed.degree).mul (hr.inv h.seed.degree) h.seed.degree)
  intro i
  simp only [Source.route,GI.Vector.Affine.Job.Seed.route,map_mul,map_inv]
  rfl

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
