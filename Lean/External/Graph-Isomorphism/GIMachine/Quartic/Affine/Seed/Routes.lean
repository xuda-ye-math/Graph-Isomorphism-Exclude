module

public import GIMachine.Quartic.Affine.Seed.Labels

@[expose] public section

/-!
# Reindexing the factor rows

Rows are indexed in the order of the breadth-first representatives.
Reading a row gives its chosen element and conversely, the first row
with the same label determines the index of an arbitrary element.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine

section One

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m} {x : Job M}
    (w : x.Seed)

def repIndex (j : w.Row) : Fin w.reps.length :=
  j.cast (show w.points.length = w.reps.length from List.length_map _)

theorem pos_get (j : w.Row) : w.pos (w.index.symm j) = w.reps.get (repIndex w j) := by
  have he : w.index.symm j = w.label (w.reps.get (repIndex w j)) := by
    change (w.reps.map w.label).get j = _
    exact List.getElem_map (l := w.reps) (f := w.label) (i := j.val) (h := j.isLt)
  rw [he,position_eq w _ (List.get_mem _ _)]

theorem position_send (j : w.Index) : w.send (w.label 1) j = w.pos j := by
  rw [Job.Seed.send,position_eq w _ w.first,inv_one,one_mul]

end One

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w)

include h

theorem position (j : ∀ a, (w a).Row) (hj : Num Γ (fun a => (j a).val)) :
    Scan.Table Γ (fun a => u a ((w a).pos ((w a).index.symm (j a)))) := by
  apply Word.congr (Atom.Probe.get (l := fun a => (w a).reps) (f := fun a => u a)
    h.reps h.degree (i := fun a => repIndex (w a) (j a)) hj)
  intro a
  simp only [pos_get]

theorem index (g : ∀ a, (M a).G) (hg : Scan.Table Γ (fun a => u a (g a))) :
    Num Γ (fun a => ((w a).index ((w a).label (g a))).val) := by
  let q := fun a => (w a).points.length
  have l := h.liftFin q
  let r := fun z : Σ a, Fin (q a) => (w z.1).pos ((w z.1).index.symm z.2)
  have test := l.same r (fun z => g z.1) (l.position Sigma.snd (Num.finIndex Γ q))
    (hg.liftFin q)
  let pred := fun a (j : (w a).Row) =>
    (w a).label ((w a).pos ((w a).index.symm j)) = (w a).label (g a)
  apply firstFin h.rows (p := pred) test (fun a => (w a).index ((w a).label (g a)))
  · intro a
    simp only [pred,Job.Seed.pos_spec,Equiv.symm_apply_apply]
  · intro a j hj he
    change (w a).label _ = _ at he
    rw [Job.Seed.pos_spec] at he
    exact hj.ne (congrArg Fin.val (((w a).index.symm_apply_eq).mp he))

theorem moved (j : ∀ a, (w a).Row) (hj : Num Γ (fun a => (j a).val))
    (g : ∀ a, (M a).G) (hg : Scan.Table Γ (fun a => u a (g a))) :
    Num Γ (fun a => ((w a).rowAction.act (j a) (g a)).val) := by
  have ht : Scan.Table Γ (fun a =>
      u a ((w a).pos ((w a).index.symm (j a)) * g a)) := by
    apply Word.congr ((h.position j hj).mul hg h.degree)
    intro a
    simp only [map_mul]
  apply (h.index _ ht).congr
  intro a
  rw [← Job.Seed.label_act,Job.Seed.pos_spec]
  rfl

theorem outer (g : ∀ a, (M a).G) (hg : Scan.Table Γ (fun a => u a (g a))) :
    Scan.Table Γ (fun a => (w a).rowAction.toPerm (g a)) := by
  let q := fun a => (w a).points.length
  have hi : Scan.Table Γ (fun a => u a (g a)⁻¹) := by
    apply Word.congr (hg.inv h.degree)
    intro a
    simp only [map_inv]
  exact Scan.table h.rows ((h.liftFin q).moved Sigma.snd (Num.finIndex Γ q)
    (fun z => (g z.1)⁻¹) (hi.liftFin q))

theorem route (j : ∀ a, (w a).Row) (hj : Num Γ (fun a => (j a).val))
    (g : ∀ a, (M a).G) (hg : Scan.Table Γ (fun a => u a (g a))) :
    Scan.Table Γ (fun a => u a
      ((w a).route ((w a).label 1) ((w a).index.symm (j a)) (g a)).val) := by
  have endRow := h.position (fun a => (w a).rowAction.act (j a) (g a)) (h.moved j hj g hg)
  apply Word.congr (((h.position j hj).mul hg h.degree).mul (endRow.inv h.degree) h.degree)
  intro a
  simp only [Job.Seed.route,position_send,map_mul,map_inv,Job.Seed.rowAction_eq]

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
