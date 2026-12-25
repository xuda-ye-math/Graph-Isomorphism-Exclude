module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Assembly.First
public import GIMachine.Quartic.Binary.Product
public import GIMachine.Quartic.Binary.Compare
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Recognizing a prime power in a listed subgroup

The search for the exponent uses at most the listed subgroup size
many trials. Candidate powers are compared in binary. In particular
there is no unary register holding an arbitrarily large power.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

namespace Bounded

theorem power_iff (p n : ℕ) (hp : 1 < p) :
    (List.range (Nat.log p n + 1)).any (fun i => decide (n = p^i)) ↔
      ∃ j : Fin n, n = p^j.val := by
  simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,hi⟩
    have hl : i < n := Nat.lt_two_pow_self.trans_le
      ((Nat.pow_le_pow_left hp i).trans hi.ge)
    exact ⟨⟨i,hl⟩,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.val,Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp hi.ge),hi⟩

theorem power {α : Type} {Γ : Formula.Context α} {p n : α → ℕ}
    (hp : Num Γ p) (hn : Num Γ n) (h : ∀ i, 1 < p i) :
    Num Γ (fun i => bit ((List.range (Nat.log (p i) (n i) + 1)).any
      (fun j => decide (n i = p i^j)))) := by
  have left := GI.RAM.Quartic.Binary.ofNum (hn.liftFin n)
  have right := GI.RAM.Quartic.Binary.pow (GI.RAM.Quartic.Binary.ofNum (hp.liftFin n))
    (Num.finIndex Γ n)
  have test := bit_and (GI.RAM.Quartic.Binary.le left right)
    (GI.RAM.Quartic.Binary.le right left)
  apply (LabelScheme.bit_exists hn (q := fun i j => n i = p i^j.val)
    (test.congr (fun _ => congrArg bit (propext le_antisymm_iff.symm)))).congr
  intro i
  exact congrArg bit (propext (power_iff _ _ (h i)).symm)

end Bounded
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

