module

public import GIReduce.LogSquared.Positions.TreePassiveAllowance

@[expose] public section

/-!
# Restriction of a finite family of tests with uniform numerical bounds
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree Discrepancy

structure Limits where
  r : ℕ
  t : ℕ
  a : ℕ
  M : ℕ
  pos : 0 < M
  fits : 2*a ≤ M

structure Panel (z : Limits) where
  I : Type
  [fin : Fintype I]
  [eq : DecidableEq I]
  T : I → Type
  [groups : ∀ i, Group (T i)]
  [points : ∀ i, Fintype (T i)]
  [equal : ∀ i, DecidableEq (T i)]
  L : Local T
  [fields : ∀ i, Finite (L.E i)]
  [vectors : ∀ i, Fintype (L.V i)]
  [vecEq : ∀ i, DecidableEq (L.V i)]
  [forms : ∀ i, Fintype (Dual (L.E i) (L.V i))]
  [formEq : ∀ i, DecidableEq (Dual (L.E i) (L.V i))]
  u : I → ℕ
  w : I → ℕ
  size : ∀ i, Nat.card (T i) ≤ 2^u i
  periods : ∀ i, Periods (T i) (2^w i)
  cap : ∀ i, u i ≤ z.a
  width : ∀ i, finrank (L.E i) (L.V i) * Nat.clog 2 (Nat.card (L.E i)) ≤ z.r
  count : Fintype.card I + 1 ≤ 2^z.r

attribute [instance] Panel.fin Panel.eq Panel.groups Panel.points Panel.equal
  Panel.fields Panel.vectors Panel.vecEq Panel.forms Panel.formEq

variable {z : Limits} (P : Panel z)

def Panel.without (B : Finset P.I) : Panel z where
  I := Remaining B
  T i := P.T i.val
  L := restrictLabels P.L B
  fields i := P.fields i.val
  vectors i := P.vectors i.val
  vecEq i := P.vecEq i.val
  forms i := P.forms i.val
  formEq i := P.formEq i.val
  u := rest B P.u
  w := rest B P.w
  size i := P.size i.val
  periods i := P.periods i.val
  cap i := P.cap i.val
  width i := P.width i.val
  count := (Nat.succ_le_succ (Fintype.card_le_of_injective _ Subtype.val_injective)).trans P.count

def Panel.rank := depth P.u Finset.univ z.M

def Panel.reserve (d c₀ : ℕ) :=
  potential (pairBits z.r z.t Test.familyCap + 3) d c₀ (fun i => 2*P.w i) P.u z.M

end Passive

end Mixed
end GI.LogSquared.Positions
end

