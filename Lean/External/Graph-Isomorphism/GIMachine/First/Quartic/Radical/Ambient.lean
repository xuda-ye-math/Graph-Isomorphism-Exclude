module

public import GIMachine.First.Quartic.Restriction.Wire

@[expose] public section

/-!
# Making the ambient packet available to a transitive call

The upper traversal keeps the ambient table in a saved register. A
uniform formula prefixes a framed copy on register zero, leaving the
saved packet and every other caller register unchanged.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Transitive

open Formula

def ambient : Context (Bits × Bits) :=
  ⟨Bool,fun b i => if b then i.1 else i.2⟩

def loc (deg : ℕ) (b : Bool) := if b then 30 + deg else 0

theorem prepend : Word ambient (fun i => First.Labels.pair i.1 i.2) :=
  First.Labels.writePair (Word.input ambient true) (Word.input ambient false)

theorem prepend_program (deg : ℕ) :
    ∃ (P : Program) (fee : ℕ → ℕ), Poly fee ∧
      ∀ (x y : Bits) (n : ℕ), x.length ≤ n → y.length ≤ n →
      ∀ s, high (deg + 18) s → s.reg (30 + deg) = x →
        RunsTo P (s.set 0 y) (s.set 0 (First.Labels.pair x y)) (fee n) := by
  have hl : ∀ i, loc deg i < 30 + (deg + 18) := by
    intro i
    cases i <;> simp only [loc,Bool.false_eq_true,ite_false,ite_true] <;> omega
  obtain ⟨P,e,hp,run⟩ := prepend.assign (loc deg) hl (show 0 < 30+(deg+18) by omega)
  refine ⟨P,e,hp,?_⟩
  intro x y n hx hy s hs ht
  have hi : high (deg + 18) (s.set 0 y) := by
    intro j hj
    rw [State.set_other _ (show j ≠ 0 by omega)]
    exact hs j hj
  have h := run (s.set 0 y) (x,y) n (by
    rintro (_|_)
    · exact State.set_here ..
    · change (s.set 0 y).reg (30+deg) = x
      rw [State.set_other _ (by omega),ht]) (by
    rintro (_|_)
    · exact hy
    · exact hx) (by rw [State.set_here]; exact hy) hi
  rwa [State.set_set] at h

end GI.RAM.First.Quartic.Transitive
