module

public import GIMachine.Execution
public import GIModel.MainStatements
public import GITheory.Bound.Cost.Window

@[expose] public section

/-!
# Polynomial windows for one fixed program

This file is the implication from the public GI statement. All degree
families below use the very same program, including their finite prefixes.
-/

namespace GI

open Filter Asymptotics

theorem Answers.mono {p : RAM.Program} {n : Nat} {G H : SimpleGraph (Fin n)}
    {w : Bits} {x y : Nat} (h : Answers p G H w x) (hle : x ≤ y) :
    Answers p G H w y := by
  obtain ⟨a, b, run, decoded, correct⟩ := h
  exact ⟨a, b, run.mono hle, decoded, correct⟩

def OnOrder (p : RAM.Program) (n d limit : Nat) : Prop :=
  ∀ (G H : SimpleGraph (Fin n)) (w : Bits),
    DegreeBound G d → DegreeBound H d → GraphEncoding G H w → Answers p G H w limit

theorem OnOrder.mono {p : RAM.Program} {n d x y : Nat} (h : OnOrder p n d x)
    (hle : x ≤ y) : OnOrder p n d y :=
  fun G H w hG hH hw => (h G H w hG hH hw).mono hle

def PolynomialWindow : Prop :=
  ∃ (p : RAM.Program) (C : Nat), 0 < C ∧
    (∀ n d, ∃ limit, OnOrder p n d limit) ∧
    ∀ D : ℕ → ℕ,
      (((fun n => (D n : ℝ) * loglogDegree (D n)) =O[atTop] (fun n => Real.logb 2 n)) →
        ∃ e : Nat, ∀ᶠ n in atTop, OnOrder p n (D n) (C * n ^ e)) ∧
      (((fun n => (D n : ℝ)) =O[atTop] (fun n => Real.logb 2 n / tripleLog n)) →
        ∃ e : Nat, ∀ᶠ n in atTop, OnOrder p n (D n) (C * n ^ e)) ∧
      (((fun n => (D n : ℝ)) =O[atTop] (fun n => Real.logb 2 n)) →
        ∃ e : Nat, ∀ᶠ n in atTop,
          OnOrder p n (D n) ⌈(C : ℝ) * (n : ℝ) ^ ((e : ℝ) * tripleLog n)⌉₊)

theorem polynomial_window_of_uniform (h : UniformGI) : PolynomialWindow := by
  obtain ⟨p, C, a, b, hC, run⟩ := h
  have full (n d : Nat) : OnOrder p n d (Budget C a b n d) := run n d
  refine ⟨p, C * 3 ^ b, by positivity, fun n d => ⟨_, full n d⟩, ?_⟩
  intro D
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    obtain ⟨e, he⟩ := Window.polynomial C a b D hd
    exact ⟨e, he.mono fun n hn => (full n (D n)).mono hn⟩
  · intro hd
    obtain ⟨e, he⟩ := Window.polynomial_divided_log C a b D hd
    exact ⟨e, he.mono fun n hn => (full n (D n)).mono hn⟩
  · intro hd
    obtain ⟨e, he⟩ := Window.logarithmic C a b D hd
    refine ⟨e, he.mono fun n hn => (full n (D n)).mono ?_⟩
    push_cast
    exact_mod_cast hn.trans (Nat.le_ceil _)

end GI
