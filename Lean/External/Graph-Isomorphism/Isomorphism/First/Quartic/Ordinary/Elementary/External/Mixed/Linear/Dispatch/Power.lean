module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Packet
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Scalar.Units
public import GIMachine.Quartic.Solvable.Multiplicative.Program

@[expose] public section

/-!
# Scalar powers without an exponentially long counter

The index is p^k-1. Compute it on a unit x by k iterations of the
map y ↦ y^p * x^(p-1), starting at the identity. Only p and k are
represented in unary. The intermediate state is a single unit.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.FiniteAlgebra.Transport

open GI.FiniteAlgebra
open Solvable.Scalar (chart encode)
open scoped IsMulCommutative

namespace Powers

variable {α : Type} {Γ : Formula.Context α}

theorem step {H : Type} [Group H] (x : H) {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (x ^ (p^k - 1)) ^ p * x ^ (p-1) = x ^ (p^(k+1)-1) := by
  rw [← pow_mul,← pow_add,pow_succ,Nat.sub_mul,one_mul]
  have := Nat.le_mul_of_pos_left p (show 0 < p^k from pow_pos hp k)
  exact congrArg (x ^ ·) (by omega)

theorem iterate {H : α → Type} [∀ i, Group (H i)] {wire : ∀ i, H i → Bits}
    (D : Solvable.Multiplicative.Data Γ H wire)
    {p k : α → ℕ} (hp : Num Γ p) (hk : Num Γ k) (pos : ∀ i, 0 < p i)
    (x : ∀ i, H i) (hx : Word Γ (fun i => wire i (x i))) :
    Word Γ (fun i => wire i (x i ^ (p i ^ k i - 1))) := by
  let y := fun i (m : ℕ) => x i ^ (p i ^ m - 1)
  let w := fun i m => wire i (y i m)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have hi : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  obtain ⟨B,hB,hsmall⟩ := D.size
  apply Word.iterate (v := w) _ hk _ hB (fun i _ _ => hsmall i _)
  · exact D.one.congr fun i => by simp only [w,y,pow_zero,Nat.sub_self]
  have curr : Word Δ (fun z => w z.1 z.2) := Word.input Δ none
  have l := (D.weaken hi).power (fun z => y z.1 z.2) curr (hp.weaken hi)
  have r := D.power x hx (hp.sub (Num.const _ 1))
  apply (D.mul hi (fun z => y z.1 z.2 ^ p z.1) (fun z => x z.1 ^ (p z.1 - 1))
    l (r.weaken hi)).congr
  intro z
  exact congrArg (wire z.1) (step (x z.1) (pos z.1) z.2)

variable {F : α → Solvable.Frame} [∀ i, (F i).N.action.Scalar]

theorem pull (h : Solvable.Data Γ F) {k : α → ℕ} (hk : Num Γ k)
    (x : ∀ i, (F i).N.action.operatorsˣ) (hx : Word Γ (fun i => encode (F i) (x i))) :
    Word Γ (fun i =>
      let _ := (chart (F i)).decEq
      Solvable.reply (F i).act ((F i).N.action.pullPower (F i).N.π (F i).N.points
        (F i).N.gens (x i) ((F i).p ^ k i - 1))) := by
  let de : ∀ i, DecidableEq (F i).N.action.operators := fun i => (chart (F i)).decEq
  let m := fun i => (F i).p ^ k i - 1
  let n := fun i => (F i).N.gens.length
  have pos := fun i => (F i).prime.out.pos
  have d := Solvable.Scalar.units h
  have chars := iterate (d.liftFin n) (h.prime.liftFin n) (hk.liftFin n)
    (fun z => pos z.1) (fun z => (F z.1).N.action.character ((F z.1).N.gens.get z.2))
    (Solvable.Scalar.characters h)
  exact Solvable.Multiplicative.available (fun i => (F i).view) (fun i => (F i).N.gens)
    (fun i => (F i).N.action.operatorsˣ)
    (fun i => (powMonoidHom (m i)).comp (F i).N.action.character)
    (fun i => x i ^ m i) (fun i => encode (F i)) d h.degree h.gens chars
    (iterate d h.prime hk pos x hx)

end Powers

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM
