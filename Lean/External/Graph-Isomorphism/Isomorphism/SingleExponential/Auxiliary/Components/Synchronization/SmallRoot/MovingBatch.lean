module

public import Isomorphism.SingleExponential.Auxiliary.Components.Engine.Choice
public import Isomorphism.SingleExponential.Auxiliary.Components.Schedule.FreshPart
public import Isomorphism.SingleExponential.Auxiliary.Operators.Collect
public import Isomorphism.SingleExponential.Auxiliary.SmallTable.Solver

@[expose] public section

/-!
# Moving-center queries as a batch on fewer letters

Use row-major numbering on the source, target and tail. Restore the
dependent replies at these positions and solve the resulting table
in the original labels. A strict relaxed table gives a restriction
because the exact problem is contained in it.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Part

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Operators
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double Adaptive First.Quartic.Inflation Affine.Mixed AnchorRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

variable {c C : ℕ}

variable {w : Site} (a : Part w) {u n : ℕ} {ρ : RightAction w.x.K (Fin u)}
    {o : Fin u} {t : Fin u → w.x.K} (ht : ∀ i, ρ.act o (t i) = i)
    {K T V : Type} [Field K] [Ring T] [Algebra K T] [AddCommGroup V] [Module K V]
    {B : Coefficients K (ρ.stabilizer o) T} {P : Anchor B V} {Q : Question P}
    {x y : Fin u → V} (W : Moving.Queries Q x y w.j.degree n w.j.p)
    (keep : a.q.goal ⊆ (Chart.centered o t ht).joint P.exactTest x y)
    (strict : (Chart.centered o t ht).joint Q x y ≠ Set.univ)
    (hn : n ≤ 2 ^ ((2*C+8015) * w.j.degree) * allowance w)
    (hu : u ≤ 2 ^ ((2*C+4) * w.j.degree))
    (hs : 0 < w.j.degree) (hc : 10*C+8017 ≤ c)

namespace Moves

def number (u k : ℕ) : (Fin u × Fin u) × Fin k ≃ Fin (u*u*k) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

theorem count {s u : ℕ} (hu : u ≤ 2 ^ ((2*C+4)*s)) (hc : 10*C+8017 ≤ c) :
    2^(4*s) * u^4 ≤ 2^(c*s) := by
  calc
    _ ≤ 2^(4*s) * (2 ^ ((2*C+4)*s))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
    _ = 2 ^ ((8*C+20)*s) := by rw [← pow_mul,← pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

abbrev job (k : (Fin u × Fin u) × Fin W.count) := W.job k.1.1 k.1.2 k.2
abbrev packet (k : (Fin u × Fin u) × Fin W.count) := (job W k).q.Reply
abbrev Raw := ∀ i, packet W ((number u W.count).symm i)

def unpack (r : Raw W) : W.Reply := fun i j d =>
  show packet W ((i,j),d) from
    (number u W.count).symm_apply_apply ((i,j),d) ▸ r (number u W.count ((i,j),d))

theorem output (r : Raw W) (i j : Fin u) (d : Fin W.count) :
    Solvable.reply (W.job i j d).u (unpack W r i j d).answer =
      Solvable.reply (job W ((number u W.count).symm (number u W.count ((i,j),d)))).u
        (r (number u W.count ((i,j),d))).answer := by
  have e {m k} (h : m = k) (v : packet W m) :
      Solvable.reply (job W k).u (h ▸ v : packet W k).answer =
        Solvable.reply (job W m).u v.answer := by cases h; rfl
  exact e ((number u W.count).symm_apply_apply ((i,j),d)) (r (number u W.count ((i,j),d)))

def requests : FreshRequests w c where
  positive := hs
  n := u*u*W.count
  count := W.total.trans (count hu hc)
  job i := job W ((number u W.count).symm i)
  smaller _ := W.size _ _ _
  small i := by
    unfold job
    rw [W.rank]
    exact hn.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))) (Nat.sub_le _ _))
  compact i := by
    unfold job
    rw [W.env]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

def finish (r : Raw W) : Nonfull a.q.goal :=
  (W.restore ht a.q.u a.q.faithful a.q.gens a.q.top (unpack W r)
    SmallTable.solver strict).weaken keep

end Moves

def movingTask : w.Task c :=
  (Moves.requests W hn hu hs hc).task a (Moves.finish a ht W keep strict)

end GI.RAM.Auxiliary.SingleExponential.Components.Part
