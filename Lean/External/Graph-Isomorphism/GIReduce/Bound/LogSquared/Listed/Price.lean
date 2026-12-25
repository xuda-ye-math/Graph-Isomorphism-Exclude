module

public import GIReduce.Bound.LogSquared.Listed.Return

@[expose] public section

/-!
# Charging the layer plan and the lifting chain

A probe, a visit and the final recovery each receive a local
polynomial reserve. The string fee is paid separately. These are
charges for a dialogue, not a bit implementation of the local steps.
-/

set_option autoImplicit false
namespace GI.LogSquared.Listed
open GI.Faithful GI.Faithful.Layer GI.FiniteAlgebra.Transport
variable {d cap : ℕ} (t : TopQuestion d) (K : Cyclic.Block)

open GI.LogSquaredBudget (domain coefficient sum product power)
variable {k j N M a b : ℕ}
open GI.Bound

def units (t : TopQuestion d) (N k : ℕ) :=
  1 + (chain t N k).levels + (chain t N k).probes

theorem counts (hs : SmallIndex j N t) :
    units t N k ≤ LogSquaredBudget 0 10 (N^26) d ∧
    1 + (chain t N k).levels ≤ LogSquaredBudget 0 4 (N^26) d := by
  have hn := hs.1.trans (Nat.le_self_pow (by decide : 26 ≠ 0) N)
  have hd : t.J.degree ≤ LogSquaredBudget 0 1 (N^26) d := by
    have := t.degree_le
    simp only [LogSquaredBudget,zero_mul,pow_zero,one_mul,pow_one]
    omega
  have ho : 1 ≤ LogSquaredBudget 0 0 (N^26) d := LogSquaredBudget.positive _ _ _ _
  have h₂ := power hd 2
  have hl := sum h₂ ho
  have hv := sum ho ((chain t N k).levels_bound.trans hl)
  exact ⟨sum hv ((chain t N k).probes_bound.trans (product hl h₂)),hv⟩

def reserve (d M k e : ℕ) := (limit d M k + (M+2))^e

theorem local_bound (d M k e : ℕ) :
    reserve d M k e ≤ LogSquaredBudget ((k+1)*e) ((2*(k+1)+2)*e) M d := by
  have h : M+2 ≤ LogSquaredBudget 0 1 M d := by simp [LogSquaredBudget]
  simpa only [reserve,limit,one_mul,Nat.add_zero,Nat.add_assoc,show (1:ℕ)+1 = 2 from rfl] using
    power (sum (power (LogSquaredBudget.domain_le d M) (k+1)) h) e

variable (A : Residual d j k) (ok : A.Correct) (e : ℕ)

def compile (ok : A.Correct) : Cyclic.Plain d j where
  run N x hs he :=
    let z := result x K A ok hs he
    (x.finishPairs z.data, (first x K A ok hs he).cost +
      (units x N k * reserve d (N^26) k e + z.data.visits * scale (limit d (N^26) k)^K.fee))

theorem correct : (compile K A e ok).Correct := fun _ _ _ _ => (result _ K A ok _ _).finish

def param (k c e a : ℕ) := a + ((k+1)*e + coefficient (k+1) c)

def size (k c e b : ℕ) :=
  b + ((10 + (2*(k+1)+2)*e) + (4 + 128 * coefficient (k+1) c) + 1) + 1

theorem price_at (hp : A.Priced a b) (hs : SmallIndex j N t) (he : t.J.cyclicLifts = []) :
    ((compile K A e ok).run N t hs he).2 ≤
      LogSquaredBudget (param k K.fee e a) (size k K.fee e b) (N^26) d := by
  have hc := counts (k := k) t hs
  have hv := (calls t K A ok hs he).trans hc.2
  have hf := fee_limit (le_refl (limit d (N^26) k)) K.fee
  have hx := start_cost t K A ok hs he (chain t N k).last (chain t N k).ascending
    (endpoint t (chain t N k)) hp
  have h := sum hx (sum (product hc.1 (local_bound d (N^26) k e)) (product hv hf))
  simp only [Nat.zero_add] at h
  exact h

theorem priced (hp : A.Priced a b) :
    (compile K A e ok).Priced (param k K.fee e a) (29 * size k K.fee e b) := by
  intro n x hs he
  have hn : n^26 ≤ Monomial.eval ⟨0,26⟩ (scale d) (n+2) := by
    simpa [Monomial.eval] using Nat.pow_le_pow_left (Nat.le_add_right n 2) 26
  simpa using (price_at x K A ok e hp hs he).trans (nested hn)

end GI.LogSquared.Listed
