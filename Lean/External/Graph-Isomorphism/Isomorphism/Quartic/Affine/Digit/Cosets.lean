module

public import Isomorphism.Quartic.Affine.Digit.Subgroup

@[expose] public section

/-!
# The action on numbered digit cosets

Comparisons use sifting in the original faithful cover. Each
destination index is recovered by comparing one product with the
ordered representatives, whose labels are pairwise distinct.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open Formula Image GI.Faithful GI.Position.Batches First.Affine.Chart

variable {α : Type} {Γ : Context α} {i : ℕ}

namespace Witness

variable (z : Witness i)

theorem tag_index (g : z.T.S) (j : z.w.Point) :
    z.w.tag (z.w.reps.get j) = z.w.tag g ↔ j.val = (z.w.pos g).val := by
  change z.w.number.symm j = z.w.tag g ↔ _
  rw [Fin.val_inj,← z.w.number.symm.injective.eq_iff]
  exact by rw [show z.w.number.symm (z.w.pos g) = z.w.tag g from z.w.number.symm_apply_apply _]

theorem destination (j : z.w.Point) (g : z.T.S) :
    z.w.action.act j g = z.w.pos (z.w.reps.get j * g) := by
  have he : z.w.pos (z.w.reps.get j) = j := z.w.number.apply_symm_apply _
  exact (congrArg (fun t => z.w.action.act t g) he).symm.trans (z.w.position _ _)

theorem subgroup_eq : listGroup (z.w.digit.gens.map z.lineAct) = z.w.D.map z.groupAct := by
  rw [listGroup_map,lineAct,← Subgroup.map_map]

end Witness

namespace Marked

variable {z : α → Witness i} (h : Marked Γ z) (solve : Solvable.Solver)
include h

theorem bound : Num Γ (fun a => max 1 (z a).d * (z a).M.dimension) := by
  apply (h.parameter.mul h.basic.parent.dimension).congr
  intro a
  rw [max_eq_right ((by decide : 1 ≤ 5).trans (z a).hd)]

include solve

theorem cosetMatches : Seed.Matches Γ (fun a => cosets (z a).w.D)
    (fun _ => QuotientGroup.mk 1) (fun a => (z a).groupAct) := by
  intro β Δ e r hr g j hg hj
  have t := h.pull (Δ := Δ) e r hr
  have hn := t.basic.parent.degree
  have test := (t.subgroup solve).member (hg.mul (hj.inv hn) hn) hn
  apply test.congr
  intro b
  let a := e b
  change bit ((z a).groupAct (g b) * ((z a).groupAct (j b))⁻¹ ∈
    listGroup ((z a).w.digit.gens.map (z a).lineAct)) = _
  rw [← map_inv,← map_mul,(z a).subgroup_eq,Subgroup.mem_map_iff_mem (z a).faithful]
  exact congrArg bit (propext (cosets_iff _ _ _).symm)

theorem reps : PermList Γ (fun a => (z a).w.reps.map (z a).groupAct) := by
  let _ : ∀ a, DecidableEq (z a).w.Tag := fun a => (z a).w.equality
  exact Seed.stages (fun a => cosets (z a).w.D) (fun _ => QuotientGroup.mk 1)
    (fun a => (z a).groupAct) (fun a => (z a).gens) h.basic.parent.degree h.bound
    h.generators (fun a => (z a).w.degree) (h.cosetMatches solve)

theorem count : Num Γ (fun a => (z a).w.reps.length) :=
  Atom.Probe.count (l := fun a => (z a).w.reps) (f := fun a => (z a).groupAct) (h.reps solve)

theorem entries : Scan.Table (Γ.bindFin fun a => (z a).w.reps.length)
    (fun y => (z y.1).groupAct ((z y.1).w.reps.get y.2)) :=
  Atom.Probe.entries (l := fun a => (z a).w.reps) (f := fun a => (z a).groupAct)
    (h.reps solve) h.basic.parent.degree

theorem position (g : ∀ a, (z a).T.S) (hg : Scan.Table Γ (fun a => (z a).groupAct (g a))) :
    Num Γ (fun a => ((z a).w.pos (g a)).val) := by
  let n := fun a => (z a).w.reps.length
  have test := h.cosetMatches solve (Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)
    (fun y => (z y.1).w.reps.get y.2) (fun y => g y.1) (h.entries solve) (hg.liftFin n)
  apply Solvable.uniqueValue (h.count solve) (fun a => ((z a).w.pos (g a)).isLt)
  exact test.congr fun y => congrArg bit (propext ((z y.1).tag_index (g y.1) y.2))

theorem action (g : ∀ a, (z a).T.S) (hg : Scan.Table Γ (fun a => (z a).groupAct (g a))) :
    Scan.Table Γ (fun a => (z a).w.action.toPerm (g a)) := by
  let n := fun a => (z a).w.reps.length
  have hn := h.count solve
  have hi : Scan.Table Γ (fun a => ((z a).w.action.toPerm (g a))⁻¹) := by
    apply Scan.table hn
    let v := fun y : Σ a, Fin (n a) => (z y.1).w.reps.get y.2 * g y.1
    have hv : Scan.Table (Γ.bindFin n) (fun y => (z y.1).groupAct (v y)) := by
      apply Word.congr ((h.entries solve).mul (hg.liftFin n) (h.basic.parent.degree.liftFin n))
      intro y
      exact congrArg (Codec.permutation _).put (map_mul (z y.1).groupAct _ _).symm
    apply ((h.liftFin n).position solve v hv).congr
    intro y
    rw [RightAction.inv_toPerm_apply,(z y.1).destination]
  exact Word.congr (hi.inv hn) fun _ => congrArg (Codec.permutation _).put (inv_inv _)

theorem actions : PermList Γ (fun a => (z a).gens.map (z a).w.action.toPerm) := by
  let l := fun a => (z a).gens
  have hn := Atom.Probe.count (l := l) (f := fun a => (z a).groupAct) h.generators
  have hg := Atom.Probe.entries (l := l) (f := fun a => (z a).groupAct)
    h.generators h.basic.parent.degree
  exact Atom.Probe.mapTables (l := l) (fun a => (z a).w.action.toPerm) hn
    ((h.liftFin fun a => (l a).length).action solve (fun y => (l y.1).get y.2) hg)

end Marked
end GI.RAM.First.Quartic.Inflation.Affine.Digit
