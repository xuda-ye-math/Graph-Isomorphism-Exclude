module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Adjust

@[expose] public section

/-!
# Exact optional unit replies and two-equation unit finding

The inverse is recoverable by a linear solve, so the physical result
consists of the success bit and the value row. The correction uses
the prescribed solutions in both systems, even when they are not unique.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open First.Image

abbrev unitCode {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    (b : Basis (Fin n) (ZMod p) A) (q : Option Aˣ) :=
  Elimination.result (axes b).tests (q.map Units.val)

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}

section Reply

variable {q : ∀ i, Option (A i)ˣ} (h : Word Γ (fun i => unitCode (b i) (q i)))
include h

theorem present : Num Γ (fun i => bit ((q i).isSome = true)) := by
  apply (h.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
  intro i
  cases q i <;> simp [bit] <;> rfl

theorem value (u : ∀ i, (A i)ˣ) (he : ∀ i, q i = some (u i)) :
    Word Γ (fun i => vector (b i) (u i).val) :=
  (h.drop (Num.const _ 1)).congr fun i => by rw [he]; rfl

theorem by_unit {w : α → Bits}
    (miss : ∀ {β : Type} (e : β → α), (∀ j, q (e j) = none) →
      Word (Γ.reindex e) (fun j => w (e j)))
    (hit : ∀ {β : Type} (e : β → α) (u : ∀ j, (A (e j))ˣ), (∀ j, q (e j) = some (u j)) →
      Word (Γ.reindex e) (fun j => vector (b (e j)) (u j).val) →
      Word (Γ.reindex e) (fun j => w (e j))) : Word Γ w := by
  apply cases_word (present h)
  · let e := @Subtype.val α (fun i => (q i).isSome = true)
    let u := fun j : {i // (q i).isSome = true} => (q (e j)).get j.property
    have eq : ∀ j, q (e j) = some (u j) := fun j => (Option.some_get j.property).symm
    exact hit e u eq (value (h.reindex e) u eq)
  · exact miss _ (fun j => Option.not_isSome_iff_eq_none.mp j.property)

end Reply

variable (h : Nonunit.Visible Γ b)
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    (c : ∀ i, Coordinates (ZMod (p i)) (V i))
    (T S : ∀ i, A i →ₗ[ZMod (p i)] V i) (x y : ∀ i, V i)
    (ht : Word Γ (fun i => Elimination.rows (c i).tests ((axes (b i)).gens.map (T i))))
    (hs : Word Γ (fun i => Elimination.rows (c i).tests ((axes (b i)).gens.map (S i))))
    (hx : Word Γ (fun i => Elimination.row (c i).tests (x i)))
    (hy : Word Γ (fun i => Elimination.row (c i).tests (y i)))

include h ht hs hx hy

theorem solvePair : Word Γ (fun i => unitCode (b i)
    (GI.FiniteAlgebra.solvePair (Double.Base.prime (p i)) (b i) (c i)
      (T i) (S i) (x i) (y i))) := by
  let a := fun i => axes (b i)
  let l := fun i => (a i).solve (c i) (T i) (x i)
  let r := fun i => (a i).solve (c i) (S i) (y i)
  have hc := Elimination.width (cs := fun i => (c i).tests) (x := x) hx
  have u := Elimination.solve a c T x h.prime h.width hc h.basis ht hx
  have v := Elimination.solve a c S y h.prime h.width hc h.basis hs hy
  change Word Γ (fun i => unitCode (b i) ((l i).bind fun t =>
    (r i).map (correctUnit (Double.Base.prime (p i)) (b i) t)))
  apply Nonunit.by_result l u
  · intro β e miss
    apply (Word.bit _ false).congr
    intro j
    rw [show _ = none from miss j]
    rfl
  intro β e t hit hw
  apply Nonunit.by_result (fun i => r (e i)) (v.reindex e)
  · intro γ f miss
    apply (Word.bit _ false).congr
    intro j
    rw [show _ = some _ from hit (f j),show _ = none from miss j]
    rfl
  intro γ f z ok hz
  have w := correct (h.reindex (e ∘ f)) (fun i => t (f i)) z (hw.reindex f) hz
  apply ((Word.bit _ true).append w).congr
  intro j
  rw [show _ = some _ from hit (f j),show _ = some _ from ok j]
  rfl

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
