module

public import Isomorphism.LogSquared.DualRAM.Display

@[expose] public section

/-! # Transparently charging composition and comparison of dual matrices -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ShortDual

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.LogSquared.StraightLine
open GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative (Data Inversion)
open scoped _root_.Classical commutatorElement

open GI.RAM.Quartic.Operators.Full

structure Visible {α : Type} (Γ : Formula.Context α) (x : α → Display) : Prop where
  prime : Num Γ (fun i => (x i).p)
  width : Num Γ (fun i => (x i).c.tests.length)
  basis : Word Γ (fun i => Elimination.rows (x i).c.tests (x i).c.gens)

namespace Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {x : α → Display}

variable (h : Visible Γ x)
include h

theorem pull {e : β → α} (inc : Inclusion Γ Δ e) : Visible Δ (fun i => x (e i)) :=
  ⟨h.prime.weaken inc,h.width.weaken inc,h.basis.weaken inc⟩

theorem size : Num Γ (fun i => (x i).size) :=
  (h.prime.add ((Elimination.count h.basis).mul h.width)).add (Num.const _ 2)

theorem one : Word Γ (fun i => (x i).encode 1) := by
  apply (identity (fun i => (x i).c) h.width h.basis).congr
  intro i
  rw [Display.encode,Display.unit]

theorem mul (a b : ∀ i, (x i).group)
    (ha : Word Γ (fun i => (x i).encode (a i)))
    (hb : Word Γ (fun i => (x i).encode (b i))) :
    Word Γ (fun i => (x i).encode (a i * b i)) := by
  have hp := product (fun i => (x i).c) (fun i => (x i).mat (a i))
    (fun i => (x i).mat (b i)) h.prime h.width h.basis ha hb
  exact hp.congr fun i => by rw [Display.encode,Display.product]

omit h in
theorem equal (a b : ∀ i, (x i).group)
    (ha : Word Γ (fun i => (x i).encode (a i)))
    (hb : Word Γ (fun i => (x i).encode (b i))) :
    Num Γ (fun i => bit (a i = b i)) := by
  apply (Inspect.equal (fun i => (x i).c.endomorphisms)
    (fun i => (x i).mat (a i)) (fun i => (x i).mat (b i)) ha hb).congr
  intro i
  exact congrArg bit (propext (x i).injective.eq_iff)

theorem data : Data Γ (fun i => (x i).group) (fun i => (x i).encode) :=
  ⟨⟨_,Cap.fixed_power h.size 3,fun i => (x i).bound⟩,h.one,
    fun inc => (h.pull inc).mul,fun {_ _ e} _ => equal (x := fun i => x (e i))⟩

end Visible

end GI.LogSquared.ShortDual
end
