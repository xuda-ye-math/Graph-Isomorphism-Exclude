module

public import GIMachine.Quartic.Affine.Operators.Rank
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Data

@[expose] public section

/-!
# Full endomorphism formulas on an affine packet

Rank-one operators generate the full algebra. Computing their rows and
composing arbitrary elements uses only the original spanning table.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)

include h


theorem endWidth : Num Γ (fun a => (M a).coords.endomorphisms.tests.length) :=
  (h.height.mul h.width).congr fun a => (M a).coords.end_lengths.2.symm

theorem endRows :
    Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests
      (M a).coords.endomorphisms.gens) :=
  Operators.Full.generators (p := p) (V := fun a => (M a).V)
    (fun a => (M a).coords) h.prime h.width h.basis

theorem endOne : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests 1) :=
  Operators.Full.identity (p := p) (V := fun a => (M a).V)
    (fun a => (M a).coords) h.width h.basis

theorem endPack (T : ∀ a, Module.End (ZMod (p a)) (M a).V)
    (ht : Word Γ (fun a => Elimination.rows (M a).coords.tests ((M a).coords.gens.map (T a)))) :
    Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (T a)) :=
  Operators.Full.pack (p := p) (V := fun a => (M a).V)
    (fun a => (M a).coords) T h.width ht

theorem endImages (T : ∀ a, Module.End (ZMod (p a)) (M a).V)
    (ht : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (T a))) :
    Word Γ (fun a => Elimination.rows (M a).coords.tests ((M a).coords.gens.map (T a))) :=
  Operators.Full.images (p := p) (V := fun a => (M a).V)
    (fun a => (M a).coords) T h.width h.basis ht

theorem endEval (T : ∀ a, Module.End (ZMod (p a)) (M a).V) (v : ∀ a, (M a).V)
    (ht : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (T a)))
    (hv : Word Γ (fun a => Elimination.row (M a).coords.tests (v a))) :
    Word Γ (fun a => Elimination.row (M a).coords.tests ((T a) (v a))) :=
  Operators.Full.apply_op (p := p) (V := fun a => (M a).V)
    (fun a => (M a).coords) T h.prime h.width h.basis ht v hv

theorem endMul (T S : ∀ a, Module.End (ZMod (p a)) (M a).V)
    (ht : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (T a)))
    (hs : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (S a))) :
    Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (T a * S a)) :=
  Operators.Full.product (p := p) (V := fun a => (M a).V)
    (fun a => (M a).coords) T S h.prime h.width h.basis ht hs

end GI.RAM.First.Quartic.Inflation.Affine.Data
