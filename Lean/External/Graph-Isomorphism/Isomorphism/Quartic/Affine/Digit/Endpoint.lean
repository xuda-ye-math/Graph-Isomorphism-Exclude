module

public import Isomorphism.Quartic.Affine.Digit.Cosets
public import GIMachine.Quartic.Affine.Digit.Align
public import Isomorphism.Quartic.Affine.Induced.Input
public import GIReduce.Vector.Affine.Induced.Domain

@[expose] public section

/-!
# The marked short-domain question

For each representative pull the designated target row back through
its local transporter. The restriction invariant places that row on
the selected line. The paired color walk supplies the allowed coset.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open Formula Image GI.Faithful GI.RAM.Quartic GI.Vector.Affine

variable {α : Type} {Γ : Context α} {i : ℕ}

namespace Witness

variable (z : Witness i)

theorem mark_eq (w : z.M.V) (hw : z.r.agree w z.v) (j : z.w.Point) :
    (z.w.bits w hw j).toNat =
      bit (¬ (z.w.test w hw (z.w.reps.get j)).answer = none) := by
  change (((z.w.tests w hw)[j.val]).1).toNat = _
  rw [Frame.Restriction.Problem.Violation.tests, Vector.getElem_ofFn]
  dsimp only
  cases (z.w.test w hw (z.w.reps.get j)).answer <;> simp [bit]

theorem small : z.w.reps.length ≤ (Scales.mk (z.d + Nat.clog 2 z.N)).P ^ (1+i) := by
  have hn := z.M.dimension_le z.h.card
  rw [Nat.add_right_comm z.d 2] at hn
  exact z.w.degree.trans (GI.Tables.Size.mul
    (GI.Tables.Size.one (Price.degree (Nat.le_add_right z.d (Nat.clog 2 z.N))))
    (hn.trans (Nat.pow_le_pow_left (Scales.mk _).degree_le_P _)))

def question : Induced.Pull (1+i) where
  d := z.d
  hd := z.hd
  N := z.N
  hN := z.h.large
  p := z.p
  P := z.P
  M := z.M.restrict z.T.gens
  m := z.m
  u := z.groupAct
  view := ⟨z.view.e,z.view.points,fun g y => z.view.action g.val y⟩
  n := z.w.reps.length
  f := z.w.action.toPerm
  allowed := z.w.allowed
  hn := z.small

end Witness

namespace Marked

variable {z : α → Witness i} (h : Marked Γ z)
include h

theorem endpoint (w : ∀ a, (z a).M.V) (hw : ∀ a, (z a).r.agree (w a) (z a).v)
    (hy : Word Γ (fun a => Elimination.row (z a).M.coords.tests (w a)))
    (g : ∀ a, (z a).T.S) (hg : Scan.Table Γ (fun a => (z a).groupAct (g a))) :
    Word Γ (fun a => (z a).lineFrame.row ((z a).w.endpoint (w a) (hw a) (g a))) := by
  let j := fun a => (z a).T.outer.act (z a).w.i (g a)
  let f := fun a => ((z a).r.route (z a).w.i (g a).val)⁻¹
  have hj := h.basic.outer (fun a => (z a).w.i) h.index (fun a => (g a).val) hg
  have hr := h.basic.row j hj w hy
  have ht := Induced.route h.basic.parent (fun a => (z a).view) h.basic.recorded
    (fun a => (z a).w.i) h.index (fun a => (g a).val) hg
  have hf : Scan.Table Γ (fun a => ((z a).u.comp (z a).r.embed) (f a)) := by
    apply Word.congr (ht.inv h.basic.parent.degree)
    intro a
    simp only [f,map_inv]
  have c := h.basic.recorded.child
  have ha := (c.evaluate (fun a => (z a).view.faithful.comp (z a).r.faithful) f hf).1
  apply (Change.on_vector c f (fun a => (z a).r.row (w a) (j a)) ha hr).congr
  intro a
  exact (line_row (z a).r.child (z a).w.x ((z a).w.endpoint (w a) (hw a) (g a))).symm

variable (solve : Solvable.Solver)
include solve

theorem colors (w : ∀ a, (z a).M.V) (hw : ∀ a, (z a).r.agree (w a) (z a).v)
    (hy : Word Γ (fun a => Elimination.row (z a).M.coords.tests (w a))) :
    Colors Γ (fun a => (z a).w.bits (w a) (hw a)) := by
  let n := fun a => (z a).w.reps.length
  let g := fun y : Σ a, Fin (n a) => (z y.1).w.reps.get y.2
  let t := h.liftFin n
  have he := t.endpoint (fun y => w y.1) (fun y => hw y.1) (hy.liftFin n) g (h.entries solve)
  have ha := t.solve_line solve
    (fun y => (z y.1).w.endpoint (w y.1) (hw y.1) (g y)) he
  exact (bit_not ha).congr fun y => ((z y.1).mark_eq (w y.1) (hw y.1) y.2).symm

theorem allowed : Word Γ (fun a => Meet.tag (z a).w.allowed) :=
  align_word (h.count solve)
    (h.colors solve (fun a => (z a).v) (fun _ _ => rfl) h.basic.source)
    (h.colors solve (fun a => (z a).T.target) (fun a => (z a).T.compatible) h.basic.target)

theorem question : Word Γ (fun a => (z a).question.input) := by
  have known : Induced.Known Γ (fun a => (z a).question) :=
    ⟨h.basic.parent.degree,h.count solve,h.generators,h.actions solve,h.allowed solve⟩
  exact known.write

end Marked
end GI.RAM.First.Quartic.Inflation.Affine.Digit
