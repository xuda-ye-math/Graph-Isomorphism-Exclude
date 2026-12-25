module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Stabilizer
public import GIMachine.Quartic.Affine.Seed.Comparison

@[expose] public section

/-!
# Testing local displacements on the original coordinates

An orbit begins at zero in the component of its own row. Hence
the displacement of a stabilizer word is simply the parent cocycle,
read modulo the component window. Pulling the target back by the
displayed transporter gives the second membership test.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra.Transport
open GI.RAM.Quartic

section One

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {x : Job M}
    (w : x.Seed) (i j : w.Index)

def rowTarget := M.action.act (w.send i j)⁻¹ (x.target - x.f (w.send i j))

theorem row_offset (g : w.labels.stabilizer i) :
    (w.localAction i).act 0 g = (w.system.window i).mkQ (x.f g.val) := by
  change (w.system.localLinear i).act g 0 + w.system.localOffset i g = _
  rw [map_zero,zero_add]
  rfl

theorem row_source_iff (g k : w.labels.stabilizer i) :
    x.f g.val - x.f k.val ∈ w.system.window i ↔
      (w.localAction i).act 0 g = (w.localAction i).act 0 k := by
  rw [row_offset,row_offset,Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]

theorem row_target_iff (g : w.labels.stabilizer i) :
    x.f g.val - rowTarget w i j ∈ w.system.window i ↔
      (w.localAction i).act 0 g = w.aim i j := by
  rw [row_offset,show w.aim i j = (w.system.window i).mkQ (rowTarget w i j) from rfl,
    Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]

end One

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x)

variable (i j : ∀ a, (w a).Row) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val))

include h hx hi

include hj in
theorem rowTargetWord :
    Word Γ (fun a => Elimination.row (M a).coords.tests
      (rowTarget (w a) ((w a).index.symm (i a)) ((w a).index.symm (j a)))) := by
  let g := fun a => (w a).send ((w a).index.symm (i a)) ((w a).index.symm (j a))
  obtain ⟨hm,hf⟩ := hx.evaluate (fun a => (h.view a).some.faithful) g (h.rowSend i j hi hj)
  have ht : Word Γ (fun a => Elimination.row (M a).coords.tests (x a).target) := hx.target
  have hd : Word Γ (fun a => Elimination.row (M a).coords.tests ((x a).f (g a))) := hf
  exact Operators.inverse (fun a => (M a).coords) (fun a => (M a).coords)
    (fun a => (M a).action.equiv (g a)) (fun a => (x a).target - (x a).f (g a))
    hx.prime hx.width hx.width hx.basis hm (Elimination.sub_row hx.prime ht hd)

theorem rowSourceTest :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ
      (fun a => (w a).localAction ((w a).index.symm (i a))) (fun _ => 0)
      (fun a => (u a).comp ((w a).labels.stabilizer ((w a).index.symm (i a))).subtype) := by
  intro β Δ e r hr g k hg hk
  have v := h.pull e r hr
  have t := hx.pull e r hr
  have f := hi.pull e r hr
  have hb := v.rowFactor (fun z => i (e z)) f
  have hd := fun z => (v.view z).some.faithful
  have h₁ := (t.evaluate hd (fun z => (g z).val) hg).2
  have h₂ := (t.evaluate hd (fun z => (k z).val) hk).2
  apply (v.in_window t _ hb _ (Elimination.sub_row t.prime h₁ h₂)).congr
  intro z
  exact congrArg bit (propext (row_source_iff _ _ (g z) (k z)))

include hj in
theorem rowTargetTest :
    Nonprincipal.Direct.Hits Γ
      (fun a => (w a).localAction ((w a).index.symm (i a))) (fun _ => 0)
      (fun a => (w a).aim ((w a).index.symm (i a)) ((w a).index.symm (j a)))
      (fun a => (u a).comp ((w a).labels.stabilizer ((w a).index.symm (i a))).subtype) := by
  intro β Δ e r hr g hg
  have v := h.pull e r hr
  have t := hx.pull e r hr
  have f := hi.pull e r hr
  have hb := v.rowFactor (fun z => i (e z)) f
  have h₁ := (t.evaluate (fun z => (v.view z).some.faithful) (fun z => (g z).val) hg).2
  have h₂ := v.rowTargetWord t (fun z => i (e z)) (fun z => j (e z)) f (hj.pull e r hr)
  apply (v.in_window t _ hb _ (Elimination.sub_row t.prime h₁ h₂)).congr
  intro z
  exact congrArg bit (propext (row_target_iff _ _ _ (g z)))

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Seed
