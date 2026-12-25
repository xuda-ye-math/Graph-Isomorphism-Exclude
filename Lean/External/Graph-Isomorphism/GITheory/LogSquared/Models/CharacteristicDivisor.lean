module

public import GITheory.LogSquared.Models.PairedWitness

@[expose] public section

/-!
# The characteristic of a successful scan divides the simple group order

Use the same paired embeddings as in the size estimates. A cardinality
inequality alone would not justify the coprime case.
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

section

variable [Finite T]

open GI.Hermitian in
theorem unitary_dvd [StarRing F] [Finite F] {I : Type} [Fintype I] [DecidableEq I]
    {z : F} (hz : star z ≠ z) (hm : 20 ≤ Nat.card I)
    (p : specialUnitaryGroup I F →* T)
    (hk : p.ker ≤ Subgroup.center (specialUnitaryGroup I F)) : Nat.card F ∣ Nat.card T :=
  (unitary_block hz hm p hk).divides

open GI.Orthogonal Module in
theorem orthogonal_dvd [Finite F] {V : Type} [AddCommGroup V] [Module F V]
    [Finite V] {Q : QuadraticForm F V} (hQ : Q.radical = ⊥) (hm : 20 ≤ finrank F V)
    (p : omegaGroup Q →* T) (hp : Function.Surjective p)
    (hk : p.ker ≤ Subgroup.center (omegaGroup Q)) : Nat.card F ∣ Nat.card T :=
  (orthogonal_block hQ hm p hp hk).divides

end

section

open _root_.CFSG.Open GI.Simple.ClassicalBridge

variable [Finite T] [Finite F] {n p r : ℕ}

theorem divisor_sp (hn : 20 ≤ 2*n) (e : Central (StatedSp n F) ≃* T) :
    Nat.card F ∣ Nat.card T :=
  (block_sp hn e).divides

theorem divisor_su (hn : 20 ≤ n) (hp : p.Prime) (hr : 1 ≤ r)
    (hf : Nat.card F = (p^r)^2) (e : Central (StatedSU n (p^r) F) ≃* T) :
    Nat.card F ∣ Nat.card T :=
  (block_su hn hp hr hf e).divides

theorem divisor_omega (hn : 20 ≤ n) (A : Matrix (Fin n) (Fin n) F)
    (hr : (quadratic A).polarBilin.Nondegenerate)
    (e : Central (matrixOmega (value A)) ≃* T) : Nat.card F ∣ Nat.card T :=
  (block_omega hn A hr e).divides

end

section
variable [DecidableEq T] {u : List T} [DecidableEq F] [Finite F]
    {s : CoverTable F} {b : Parameter} {t : Tag F b.m}

theorem Certified.field_dvd [Finite T] (hb : Fits u.length b)
    (hf : Nat.card F = b.p^b.a) (ht : Eligible b t) (h : Certified u s b t) :
    Nat.card F ∣ Nat.card T :=
  (Certified.field_block hb hf ht h).divides

end

open PowerCode

theorem Ready.prime_dvd [Finite T] [DecidableEq T] {u : List T}
    {hu : ∀ x, x ∈ u} {a : Answer u.length} (h : Ready hu a) :
    a.1.val.p ∣ Nat.card T := by
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  have : NeZero a.1.val.a := ⟨Nat.ne_of_gt a.1.fits.2.2.1⟩
  let _ := build a.1.val.p a.1.val.a
  have hf := PowerCode.size a.1.val.p a.1.val.a
  have hd := Certified.field_dvd a.1.fits hf h.1.1 h.1.2.1
  rw [hf] at hd
  exact (dvd_pow_self _ (NeZero.ne _)).trans hd

end GI.LogSquared.Models


