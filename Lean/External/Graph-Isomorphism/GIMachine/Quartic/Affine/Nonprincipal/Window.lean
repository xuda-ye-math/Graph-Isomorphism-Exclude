module

public import GIMachine.Quartic.Affine.Nonprincipal.Tests
public import GIMachine.Quartic.Affine.Seed.Generators
public import GIMachine.Quartic.Solvable.Evaluate.Affine
public import GIMachine.Quartic.Affine.Operators.Eval

@[expose] public section

/-!
# Membership in a local fixed space

Use the exact lifted factor generators. For each lift, compute its
action on a supplied row using the images of the spanning vectors.
The row lies in the window precisely when every comparison succeeds.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.First.Affine.Chart.Letters GI.RAM.Quartic

section One

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {x : Job M} (w : x.Seed) (i : w.Index)

theorem window_iff (v : M.V) :
    v ∈ w.system.window i ↔ ∀ g ∈ w.factorGens i, M.action.act g v = v := by
  change w.lift i ≤ M.action.vectors.stabilizer v ↔ _
  rw [← w.factorGens_eq i,listGroup,Subgroup.closure_le]
  rfl

end One

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w)
    (hx : Data Γ u x)

include h hx

theorem in_window (i : ∀ a, (w a).Index)
    (hl : PermList Γ (fun a => ((w a).factorGens (i a)).map (u a)))
    (v : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a))) :
    Num Γ (fun a => bit (v a ∈ (w a).system.window (i a))) := by
  let s := fun a => (w a).factorGens (i a)
  let k := fun a => (s a).length
  let t := fun z : Σ a, Fin (k a) => (s z.1).get z.2
  have hd := hx.liftFin k
  have hm := hd.evaluate (fun z => (h.view z.1).some.faithful) t
    (Atom.Probe.entries (l := s) (f := fun a => u a) hl hx.degree)
  have hw := Operators.eval (Γ := Γ.bindFin k) (fun z => (M z.1).coords)
    (fun z => (M z.1).coords.tests) (fun z => (M z.1).action.act (t z))
    (fun z => v z.1) hd.prime hd.width hd.width hd.basis hm.1 (hv.liftFin k)
  have hk := Atom.Probe.count (l := s) (f := fun a => u a) hl
  apply (every (l := s) (p := fun a g =>
    row (M a).coords ((M a).action.act g (v a)) = row (M a).coords (v a))
    hk (Principal.equal_num hw (hv.liftFin k))).congr
  intro a
  simp only [Nonprincipal.same_row,window_iff,s]

theorem window (v : ∀ a, (M a).V)
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a))) :
    Num Γ (fun a => bit (v a ∈ (w a).system.window ((w a).label 1))) :=
  h.in_window hx (fun a => (w a).label 1) h.factorGens v hv

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
