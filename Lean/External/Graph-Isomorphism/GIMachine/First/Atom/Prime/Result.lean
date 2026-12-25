module

public import GIMachine.First.Atom.Prime.State
public import GIMachine.First.Atom.Prime.Pick

@[expose] public section

/-!
# The least-prime power of a visible permutation

Iterating the point update once per point produces the exact exponent
used by the abstract search. The bound on the work word depends only
on the degree, independently of the element order.
-/

namespace GI.RAM.First.Atom

open GI.Faithful (Perm)
open Formula

variable {α : Type} {Γ : Context α} {n : α → ℕ} {g : (a : α) → Perm (n a)}

theorem Prime.result (hn : Num Γ n) (hg : Scan.Table Γ g) :
    Scan.Table Γ (fun a => (g a) ^ (orderOf (g a) / (orderOf (g a)).minFac)) := by
  let v := fun a i => Prime.state (g a) i
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have h₀ : Word Γ (fun a => v a 0) :=
    ((Num.const _ 0).put.append ((Num.const _ 1).put.append hg)).congr
      (fun a => (Prime.initial (g a)).symm)
  have h₁ : Num Δ (fun z => n z.1) := hn.pull Prod.fst some (fun _ _ => rfl)
  have h₂ : Word Δ (fun z => Prime.state (g z.1) z.2) := Word.input Δ none
  have next := Prime.step (f := fun z : α × ℕ => g z.1) (i := Prod.snd) h₁ h₂
  have t := hn.add (Num.const _ 1)
  have hb := t.add ((hn.add (Num.const _ 2)).add (t.mul t))
  have result := Word.iterate (v := v) h₀ hn next hb
    (fun a i hi => Prime.state_bound (g a) i hi)
  apply (result.afterFields (Num.const Γ 2)).congr
  intro a
  simp only [v,Prime.output,Prime.product_eq,Prime.reduced]

theorem prime (hn : Num Γ n) (hg : Scan.Table Γ g) (_hne : ∀ a, g a ≠ 1) :
    Scan.Table Γ (fun a => (g a) ^ (orderOf (g a) / (orderOf (g a)).minFac)) :=
  Prime.result hn hg

end GI.RAM.First.Atom
