module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Copies
public import GIReduce.Auxiliary.Projection.Specified

@[expose] public section

/-!
# Exact corrections for a prescribed label

Use the original row action followed by span alignment and the
cyclic transport in the other algebra. A successful reply exposes
the values of both units in their own ordered bases.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open First.Image GI.Auxiliary.Projection

def pairCode {p m r : ℕ} [Fact p.Prime] {A D : Type} [Ring A] [Ring D]
    [Algebra (ZMod p) A] [Algebra (ZMod p) D] (a : Basis (Fin m) (ZMod p) A)
    (d : Basis (Fin r) (ZMod p) D) : Option (Aˣ × Dˣ) → Bits
  | none => [false]
  | some (u,v) => [true] ++ Double.join (vector a u.val) (vector d v.val)

section

variable {α : Type} {Γ : Formula.Context α} {p m r : α → ℕ} [∀ i, Fact (p i).Prime]
    {A D : α → Type} [∀ i, Ring (A i)] [∀ i, Ring (D i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] [∀ i, Algebra (ZMod (p i)) (D i)]
    {a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (A i)}
    {d : ∀ i, Basis (Fin (r i)) (ZMod (p i)) (D i)}
    {q : ∀ i, Option ((A i)ˣ × (D i)ˣ)} (h : Word Γ (fun i => pairCode (a i) (d i) (q i)))
include h

theorem pair_present : Num Γ (fun i => bit ((q i).isSome = true)) := by
  apply (h.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
  intro i
  rcases q i with _|⟨u,v⟩ <;> simp [bit,pairCode]

theorem pair_values (u : ∀ i, (A i)ˣ × (D i)ˣ) (he : ∀ i, q i = some (u i)) :
    Word Γ (fun i => vector (a i) (u i).1.val) ∧
    Word Γ (fun i => vector (d i) (u i).2.val) :=
  Double.read_join ((h.drop (Num.const _ 1)).congr fun i => by rw [he]; rfl)

end

namespace Correction

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {m r : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {A : ∀ i, Side (ZMod (p i)) (G i) (V i)}
    {D : ∀ i, Subalgebra (ZMod (p i)) (RowEnd (ZMod (p i)) (V i))}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (A i).coeff}
    {d : ∀ i, Basis (Fin (r i)) (ZMod (p i)) (D i)}
    (h : Correction Γ b a) (k : Correction Γ b d)
    (x y : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i)))
    (g : ∀ i, G i)
    (hg : Word Γ (fun i => vector (rowEndBasis (b i)) ((A i).action (g i)).val))

include h hg

theorem corrected (u : ∀ i, (A i).coeffˣ)
    (hu : Word Γ (fun i => vector (a i) (u i).val)) :
    Word Γ (fun i => vector (rowEndBasis (b i)) ((A i).matrix (g i,u i)).val) :=
  h.space.endRing.mul _ _ hg (h.includeValue _ hu)

include k hx hy

theorem first :
    Word Γ (fun i => unitCode (a i)
      (Side.firstUnit (Double.Base.prime (p i)) (b i) (A i) (a i) (d i) (x i) (y i) (g i))) :=
  h.align (fun i => (A i).context) (fun i => cyclicRows (d i) (x i))
    (fun i => cyclicRows (d i) (y i)) g (k.cyclic x hx) (k.cyclic y hy) hg

theorem second (u : ∀ i, (A i).coeffˣ)
    (hu : Word Γ (fun i => vector (a i) (u i).val)) :
    Word Γ (fun i => unitCode (d i)
      (Side.secondUnit (A := A i) (Double.Base.prime (p i)) (b i) (d i)
        (x i) (y i) (g i) (u i))) :=
  k.transport (fun i => push (x i) ((A i).matrix (g i,u i))) y
    (h.space.eval _ (h.corrected (A := A) g hg u hu) x hx) hy

theorem specified :
    Word Γ (fun i => pairCode (a i) (d i)
      (Side.specified (A := A i) (Double.Base.prime (p i)) (b i) (a i) (d i)
        (x i) (y i) (g i))) := by
  let l := fun i =>
    Side.firstUnit (Double.Base.prime (p i)) (b i) (A i) (a i) (d i) (x i) (y i) (g i)
  let r := fun i =>
    Side.secondUnit (A := A i) (Double.Base.prime (p i)) (b i) (d i) (x i) (y i) (g i)
  change Word Γ (fun i => pairCode (a i) (d i) ((l i).bind fun u => (r i u).map (Prod.mk u)))
  apply by_unit (q := l) (h.first (A := A) k x y hx hy g hg)
  · intro β e miss
    exact (Word.bit _ false).congr fun j => by rw [miss]; rfl
  intro β e u hit hu
  have v := (h.reindex e).second (A := fun i => A (e i)) (k.reindex e)
    (fun i => x (e i)) (fun i => y (e i)) (hx.reindex e) (hy.reindex e)
    (fun i => g (e i)) (hg.reindex e) u hu
  apply by_unit (q := fun j => r (e j) (u j)) v
  · intro γ f miss
    exact (Word.bit _ false).congr fun j => by rw [hit,Option.bind_some,miss]; rfl
  intro γ f t ok ht
  exact ((Word.bit _ true).append (Double.join_word (hu.reindex f) ht)).congr fun j => by
    rw [hit,Option.bind_some,ok]
    rfl

end Correction

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
