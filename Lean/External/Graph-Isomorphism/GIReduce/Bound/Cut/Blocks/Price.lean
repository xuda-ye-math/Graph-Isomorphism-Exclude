module

public import GIReduce.Bound.Cut.Blocks.Events

@[expose] public section

/-!
# A single polynomial charge for the structural cut

The budget depends only on the faithful degree and the supplied
ambient generator length. Neither group elements nor subgroups
are enumerated.
-/

namespace GI.Faithful

open GI.Tables

namespace CutWork

variable {N n v l k a : ℕ} (h : 2 ≤ N)
include h

theorem letters_bound (hl : l ≤ N^a) : letters l ≤ N^(max 1 (1+a)+1) :=
  Size.plus h (Size.one (by omega : 1 ≤ N)) (Size.mul (Size.one h) hl)

theorem orbit_bound (hv : v ≤ N^k) (hl : l ≤ N^a) :
    orbit v l ≤ N^(k + ((k+(max 1 (1+a)+1))+(k+(max 1 (1+a)+1)))) := by
  have hb := Size.mul hv (letters_bound h hl)
  rw [orbit,pow_two]
  exact Size.mul hv (Size.mul hb hb)

variable (hn : n ≤ N) (hl : l ≤ n^2)
include hn hl

theorem levels_bound : levels n l ≤ N^17 := by
  have h₁ := Size.one hn
  have h₂ := Nat.pow_le_pow_left hn 2
  have hfour : 4 ≤ N^2 := Nat.pow_le_pow_left h 2
  have hbit := Size.one (by omega : 1 ≤ N)
  have hs := Size.plus h h₂ hbit
  have hc := Size.plus h hfour h₁
  have hp : pass n l ≤ N^10 :=
    Size.mul (Size.mul h₂ (Size.plus h hc (letters_bound h (hl.trans h₂)))) hs
  have ht : test n ≤ N^8 :=
    Size.mul (Size.mul h₂ (Size.plus h hfour (Size.mul (Size.one h) h₁))) hs
  have he := Size.plus h (Size.mul h₂ hp) (Size.mul (Size.one h) ht)
  have hw : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  exact Size.up h (Size.mul (Size.mul (Size.one (hw.trans hn)) h₂) he) (by decide)

theorem kernel_bound : kernel n l ≤ N^55 := by
  have h₁ := Size.one (by omega : 1 ≤ N)
  have hv := Size.mul (Size.one h) (Size.one hn)
  have hv₂ : (2*n)^2 ≤ N^4 := by rw [pow_two]; exact Size.mul hv hv
  have hb : raw n l ≤ N^5 := Size.plus h (hl.trans (Nat.pow_le_pow_left hn 2)) hv₂
  have hf : fuel (2*n) ≤ N^5 := Size.plus h hv₂ h₁
  have hl' := Size.plus h hb hf
  have ha := Size.mul (Size.one h) hl'
  have hc : candidates (2*n) (raw n l) ≤ N^16 :=
    Size.mul hf (Size.mul hv (Size.mul hv ha))
  have hr := Size.plus h (Size.plus h hc (Size.mul hf hv)) h₁
  have ht := Size.mul hv (Size.plus h (orbit_bound h hv hl')
    (Size.mul hv (letters_bound h hl')))
  exact Size.up h (Size.mul (Size.plus h hb h₁) (Size.mul hr ht)) (by decide)

theorem units_bound : units n l ≤ N^64 := by
  have h₁ := Size.one hn
  have ht := Size.mul h₁ (orbit_bound h h₁ (hl.trans (Nat.pow_le_pow_left hn 2)))
  have hw := Size.plus h (Size.mul (Size.one h) h₁) (Size.one (by omega : 1 ≤ N))
  have hs : (2*n+1)^6 ≤ N^18 := by
    rw [show 18 = 3*6 by decide,pow_mul]
    exact Nat.pow_le_pow_left hw _
  exact Size.up h (Size.plus h (Size.plus h (Size.plus h ht (levels_bound h hn hl)) hs)
    (kernel_bound h hn hl)) (by decide)

end CutWork

variable {d : ℕ} (x : Input d)

def terminalUnits := CutWork.units x.degree x.cover.generators.length

theorem terminalUnits_bound : terminalUnits x ≤ (x.degree + 2)^64 :=
  CutWork.units_bound (by omega) (by omega) x.compact.1

end GI.Faithful
