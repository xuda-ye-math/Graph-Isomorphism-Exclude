module

public import GIReduce.Bound.Ordinary.Nonprincipal.First

@[expose] public section

/-!
# Structural cost of assembling and lifting the orbit table

Count the matrix projection, the sampled rectangle checks, the chart
generators, one lift per selected row and top generator, both input
lists after normalization and the uncompressed final inverse image.
The operation exponent is the table rate. These are structural fees,
with the cost of implementing one operation treated separately.
-/

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tables

structure Counts where
  cover : ℕ
  top : ℕ
  rows : ℕ
  gens : ℕ
  kernel : ℕ
  chart : ℕ

namespace Counts

variable (l : Counts)

def width := max 16 (max l.cover (max l.top (max l.rows
  (max l.gens (max l.kernel l.chart)))))

def right := l.top^2 + l.rows * (l.cover*l.cover + (l.top+l.cover)*(l.cover+l.top))

def left := l.right + (l.gens + (l.top+l.chart)*(l.chart+l.top))

def pulled := l.chart^2 + (l.gens + (l.chart+l.cover)*(l.cover+l.chart))

def checks := l.rows^4 * (l.top^2 + 1)^3

def units :=
  (l.checks + l.rows^2 * (l.cover^2+1)) +
  ((l.gens + l.rows*l.kernel)*l.chart +
    (l.rows*(l.top^2+1) + (l.right+(l.left+l.pulled))*l.chart))

def fee (e : ℕ) := l.units * l.width^e

theorem bounds :
    2 ≤ l.width ∧ l.cover ≤ l.width ∧ l.top ≤ l.width ∧ l.rows ≤ l.width ∧
    l.gens ≤ l.width ∧ l.kernel ≤ l.width ∧ l.chart ≤ l.width := by
  have hh := le_refl l.width
  unfold width at hh ⊢
  simp only [max_le_iff] at hh
  exact ⟨(by decide : 2 ≤ 16).trans hh.1,hh.2⟩

theorem lists :
    l.right ≤ l.width^7 ∧ l.left ≤ l.width^8 ∧ l.pulled ≤ l.width^6 := by
  obtain ⟨h₂,hc,ht,hr,hg,_,hn⟩ := l.bounds
  have pair {x y : ℕ} (hx : x ≤ l.width) (hy : y ≤ l.width) :
      (x+y)*(y+x) ≤ l.width^4 :=
    Size.mul (Size.add h₂ (Size.one hx) (Size.one hy)) (Size.add h₂ (Size.one hy) (Size.one hx))
  have h : l.right ≤ l.width^7 := Size.plus h₂ (Nat.pow_le_pow_left ht 2)
    (Size.mul (Size.one hr) (Size.plus h₂ (Size.mul (Size.one hc) (Size.one hc)) (pair ht hc)))
  exact ⟨h,Size.plus h₂ h (Size.plus h₂ (Size.one hg) (pair ht hn)),
    Size.plus h₂ (Nat.pow_le_pow_left hn 2) (Size.plus h₂ (Size.one hg) (pair hn hc))⟩

theorem trials : l.checks ≤ l.width^13 := by
  obtain ⟨h₂,_,ht,hr,_⟩ := l.bounds
  have h := Size.plus h₂ (Nat.pow_le_pow_left ht 2) (Size.one ((by decide : 1 ≤ 2).trans h₂))
  exact Size.mul (Nat.pow_le_pow_left hr 4) ((Nat.pow_le_pow_left h 3).trans_eq (pow_mul _ _ _).symm)

theorem units_le : l.units ≤ l.width^15 := by
  obtain ⟨h₂,hc,ht,hr,hg,hk,hn⟩ := l.bounds
  obtain ⟨hR,hL,hP⟩ := l.lists
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans h₂)
  have h₃ := Size.mul (Nat.pow_le_pow_left hr 2) (Size.plus h₂ (Nat.pow_le_pow_left hc 2) h₁)
  have h₄ := Size.mul (Size.plus h₂ (Size.one hg) (Size.mul (Size.one hr) (Size.one hk))) (Size.one hn)
  have h₅ := Size.mul (Size.one hr) (Size.plus h₂ (Nat.pow_le_pow_left ht 2) h₁)
  have h₆ := Size.mul (Size.plus h₂ hR (Size.plus h₂ hL hP)) (Size.one hn)
  exact Size.plus h₂ (Size.plus h₂ l.trials h₃) (Size.plus h₂ h₄ (Size.plus h₂ h₅ h₆))

theorem fee_bound (e : ℕ) : l.fee e ≤ l.width^(15+e) :=
  Size.mul l.units_le le_rfl

end Counts

def assembly (r : Rates) (a : ℕ) := Perfect.raise (extent a).asWork (15+r.operation)
def combinedWork (r : Rates) (a : ℕ) := (assembly r a).plus (firstWork r a)
def combinedCalls (r : Rates) (a : ℕ) := (firstCalls r a).plus ⟨0,0⟩

end GI.Faithful.Ordinary.OrbitSolver
