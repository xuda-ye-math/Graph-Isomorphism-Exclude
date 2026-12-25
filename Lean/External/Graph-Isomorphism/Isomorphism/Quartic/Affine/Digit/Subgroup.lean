module

public import Isomorphism.Quartic.Affine.Digit.Scalar
public import GIMachine.Quartic.Affine.Digit.Prime
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Site
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Restrict

@[expose] public section

/-!
# The selected digit subgroup

Solve the affine equation at the source to obtain its full scalar
stabilizer. Shortening that list yields the kernel used by the
ordered small-prime search.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open Formula Image GI.Faithful GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {i : ℕ}

namespace Marked

variable {z : α → Witness i} (h : Marked Γ z) (solve : Solvable.Solver)
include h solve

theorem kernelReply : Word Γ (fun a => Solvable.reply (z a).lineAct (z a).w.kernelRun.answer) := by
  have e := h.equation (fun a => (z a).w.source) h.source
  apply (solve e).congr
  intro a
  change Solvable.reply (z a).lineFrame.act (z a).w.kernelRun.answer = _
  rw [(z a).lineAct_eq]
  rfl

theorem kernelList : PermList Γ (fun a => (z a).w.kernelList.map (z a).lineAct) := by
  have hg := (Solvable.parts (fun a => (z a).lineAct) (fun a => (z a).w.kernelRun.answer)
    h.basic.parent.degree (h.kernelReply solve)).1
  apply Word.congr (hg.compressed h.basic.parent.degree)
  intro a
  exact congrArg (Codec.permutation _).list.put
    (Atom.Grow.reduce_map (z a).w.domain (z a).lineAct (z a).lineFaithful
      (Solvable.generators (z a).w.kernelRun.answer)).symm

theorem subgroup : PermList Γ (fun a => (z a).w.digit.gens.map (z a).lineAct) := by
  let _ : ∀ a, IsCyclic (z a).w.scalar.left.range := fun a => (z a).w.cyclic
  exact choose_word (fun a => (z a).lineAct) (fun a => (z a).w.frame.gens)
    (fun a => (z a).w.kernelList) (fun a => (z a).w.domain) (fun a => (z a).w.scalar.left)
    (fun a => (z a).lineFaithful) (fun a => (z a).w.frame.generated)
    (fun a => (z a).w.kernelList_exact) (fun a => (z a).w.bounded)
    h.basic.parent.degree h.parameter h.lineGenerators (h.kernelList solve)

theorem solve_line (y : ∀ a, (z a).w.Line)
    (hy : Word Γ (fun a => (z a).lineFrame.row (y a))) :
    Num Γ (fun a => bit ((((z a).lineJob (y a)).restrict (z a).w.digit.gens 1).solve.answer =
      none)) := by
  have hs : PermList Γ (fun a => (z a).w.digit.gens.map (z a).lineFrame.act) := by
    apply Word.congr (h.subgroup solve)
    intro a
    dsimp only
    rw [(z a).lineAct_eq]
    rfl
  have one : Scan.Table Γ (fun a => (z a).lineFrame.act 1) :=
    Word.congr (Scan.Table.identity h.basic.parent.degree) fun a =>
      congrArg (Codec.permutation _).put (map_one (z a).lineFrame.act).symm
  have data := (h.equation y hy).restrict Solvable.evaluates (fun a => (z a).w.digit.gens)
    hs (fun _ => 1) one
  exact Solvable.absent _ _ (solve data)

end Marked
end GI.RAM.First.Quartic.Inflation.Affine.Digit
