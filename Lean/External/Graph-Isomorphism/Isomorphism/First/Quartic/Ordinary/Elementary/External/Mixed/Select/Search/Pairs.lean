module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Bounded.Run
public import GIMachine.First.Quartic.Restriction.Offset

@[expose] public section

/-!
# Ordered witnesses on the product of generators and positions

A pair is addressed in row-major order. The row index chooses the
original generator occurrence, while the column index is exactly the
visible position rank used by the outer action.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

namespace Pass

variable (x : Pass)

abbrev rows := internal x.js
abbrev outerAct := Selection.outer x.a.w x.ι
abbrev motion := (Ordered.outer x.a.w x.a.d).comp x.ι
abbrev rank := Ordered.number x.a.d
abbrev sites := x.rows ×ˢ x.a.d.points
abbrev move := Selection.moveWitness x.a.w x.ι x.rows x.a.d.points
abbrev atHome := Selection.localWitness x.a.w x.ι x.rows x.a.d.points

theorem motion_eq : x.motion = x.rank.permCongrHom.toMonoidHom.comp x.outerAct.toPerm := by
  unfold outerAct Selection.outer
  rw [RightAction.toPerm_ofPerm]
  rfl

theorem position (j : Fin x.sites.length) :
    x.rank (x.sites.get j).2 =
      (Restriction.position x.rows x.a.d.points j).cast (Ordered.length x.a.d) := by
  rw [Restriction.source_position]
  exact x.rank.apply_symm_apply ((Restriction.position x.rows x.a.d.points j).cast (Ordered.length x.a.d))

end Pass

variable {α β : Type} {Γ : Formula.Context α} {x : α → Pass}

namespace Known

variable (h : Known Γ x)
include h

theorem motion : Convert Γ (fun i => (x i).jact) (fun i => (x i).motion) := by
  refine ⟨h.scene.degree,?_⟩
  intro β Δ e r he g hg
  exact Atom.Pointwise.left_table (p := fun z => (x (e z)).motion (g z))
    (h.scene.count.pull e r he) hg (fun _ => Lift.left _)

theorem row_count : Num Γ (fun i => (x i).rows.length) :=
  Atom.Probe.count (l := fun i => (x i).rows) (f := fun i => (x i).jact)
    h.internal_terminal

theorem position_count : Num Γ (fun i => (x i).a.d.points.length) :=
  h.scene.count.congr (fun _ => (Ordered.length _).symm)

theorem site_count : Num Γ (fun i => (x i).sites.length) :=
  (h.row_count.mul h.position_count).congr (fun _ => (List.length_product _ _).symm)

variable (j : ∀ i, Fin (x i).sites.length) (hj : Num Γ (fun i => (j i).val))
include hj

theorem source :
    Scan.Table Γ (fun i => (x i).jact ((x i).sites.get (j i)).1) := by
  let k := fun i => Restriction.source (x i).rows (x i).a.d.points (j i)
  have hk : Num Γ (fun i => (k i).val) :=
    Restriction.source_num (i := j) h.position_count hj
  apply Word.congr (Atom.Probe.get (l := fun i => (x i).rows) (f := fun i => (x i).jact)
    h.internal_terminal h.scene.degree (i := k) hk)
  intro i
  simp only [Pass.sites,Restriction.source_position,k]

theorem position : Num Γ (fun i => ((x i).rank ((x i).sites.get (j i)).2).val) := by
  simp only [Pass.position,Fin.val_cast]
  exact Restriction.position_num (i := j) h.position_count hj

end Known
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

