module

public import Isomorphism.LogSquared.DualRAM.Operations

@[expose] public section

/-! # Recovering inverse matrices from the same displayed generator images -/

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

namespace Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {x : α → Display}

open GI.RAM.Quartic.Elimination

variable (h : Visible Γ x)
include h

theorem lift (n : α → ℕ) : Visible (Γ.bindFin n) (fun z => x z.1) :=
  ⟨h.prime.liftFin n,h.width.liftFin n,h.basis.liftFin n⟩

theorem rowsOf (g : ∀ i, (x i).group) (w : Word Γ (fun i => (x i).encode (g i))) :
    Word Γ (fun i => rows (x i).c.tests ((x i).c.gens.map ((x i).mat (g i)))) :=
  Operators.Full.images (fun i => (x i).c) (fun i => (x i).mat (g i)) h.width h.basis w

theorem preimage (g : ∀ i, (x i).group) (v : ∀ i, (x i).V)
    (w : Word Γ (fun i => (x i).encode (g i)))
    (hw : Word Γ (fun i => row (x i).c.tests (v i))) :
    Word Γ (fun i => row (x i).c.tests ((x i).mat (g i)⁻¹ (v i))) := by
  let c := fun i => (x i).c
  exact Operators.inverse (Γ := Γ) (p := fun i => (x i).p)
    (V := fun i => (x i).V) (W := fun i => (x i).V)
    c c (fun i => (x i).iso (g i)) v
    h.prime h.width h.width h.basis (h.rowsOf g w) hw

theorem inverse (g : ∀ i, (x i).group) (w : Word Γ (fun i => (x i).encode (g i))) :
    Word Γ (fun i => (x i).encode (g i)⁻¹) := by
  let n := fun i => (x i).c.gens.length
  let y := fun z : Σ i, Fin (n i) => (x z.1).c.gens.get z.2
  have source := all_rows (cs := fun i => (x i).c.tests)
    (xs := fun i => (x i).c.gens) h.width h.basis
  have back := (h.lift n).preimage (fun z => g z.1) y (w.liftFin n) source
  have rows := map_rows (p := fun i => (x i).p) (V := fun i => (x i).V)
    (l := fun i => (x i).c.gens) (cs := fun i => (x i).c.tests)
    (fun i => (x i).mat (g i)⁻¹) (count h.basis) back
  exact Operators.Full.pack (fun i => (x i).c) (fun i => (x i).mat (g i)⁻¹) h.width rows

theorem inversion : Inversion Γ (fun i => (x i).group) (fun i => (x i).encode) :=
  fun inc => (h.pull inc).inverse

theorem commutator (a b : ∀ i, (x i).group)
    (ha : Word Γ (fun i => (x i).encode (a i)))
    (hb : Word Γ (fun i => (x i).encode (b i))) :
    Word Γ (fun i => (x i).encode ⁅a i,b i⁆) :=
  h.mul _ _ (h.mul _ _ (h.mul a b ha hb) (h.inverse a ha)) (h.inverse b hb)

end Visible

end GI.LogSquared.ShortDual
end
