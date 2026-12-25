module

public import Isomorphism.LogSquared.CoordinateRAM.SearchLength
public import Isomorphism.LogSquared.CoordinateRAM.TableEquations

@[expose] public section

/-! # Test tuple stabilizers one digit at a time, including the empty tuple -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


namespace TensorPlay
open GI.LogSquared.Classical.Twist.Data GI.LogSquared.Wide.Wire.ModelPlay

variable {H A : α → Type} [∀ i, Group (H i)] [∀ i, MulAction (H i) (A i)]
    {table : ∀ i, List (H i)} {l : ∀ i, List (A i)} {d h : α → ℕ}

theorem tupleFix (w : FixesItem Γ table l) (hl : Num Γ (fun i => (l i).length))
    (hd : Num Γ d) (hp : Num Γ (fun i => (l i).length ^ d i))
    (pos : ∀ i, 0 < (l i).length) :
    FixesItem Γ table (fun i => tuples (l i) (d i)) := by
  intro β Δ e u j r hj hr
  let q := fun z (k : Fin (d (e z))) =>
    (table (e z)).get (j z) • ((tuples (l (e z)) (d (e z))).get (r z) k) =
      (tuples (l (e z)) (d (e z))).get (r z) k
  apply (everyDigit (q := q) (hd.weaken u) ?_).congr
  · exact fun _ => congrArg bit (propext funext_iff.symm)
  intro γ Θ a v k hk
  let t := chain u v
  choose s hs eq using fun z => coordinate (l (e (a z))) (d (e (a z))) (r (a z)) (k z)
  have hs' : Num Θ (fun z => (s z).val) :=
    (digit_num (hl.weaken t) (hd.weaken t) (hp.weaken t) (fun z => pos (e (a z)))
      (hr.weaken v) hk).congr (fun z => (hs z).symm)
  apply (w _ t (fun z => j (a z)) s (hj.weaken v) hs').congr
  intro z
  rw [eq z]

theorem searchFix (w : FixesItem Γ table l) (hl : Num Γ (fun i => (l i).length))
    (hh : Num Γ h) (large : ∀ i, 1 < (l i).length) (pos : ∀ i, 0 < h i) :
    let ts := fun i => tuples (l i) (searchLength (l i).length (h i))
    Num Γ (fun i => (ts i).length) ∧ FixesItem Γ table ts := by
  have b := searchSize hl hh large pos
  exact ⟨b.congr fun _ => (tuples_size ..).symm,
    tupleFix (table := table) (l := l) (@w) hl (searchDepth hl hh large) b
      (fun i => Nat.zero_lt_of_lt (large i))⟩

end TensorPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
