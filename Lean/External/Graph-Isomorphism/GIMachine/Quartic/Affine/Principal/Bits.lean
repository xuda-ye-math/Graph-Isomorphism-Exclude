module

public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Equality tests on finite reports

The two reports may have different lengths. The comparison first
checks the lengths and then tests every bit of the first report.
All attempted reads past the end of the second return zero.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image
open GI.RAM.First.Quartic.LabelScheme

variable {α : Type} {Γ : Context α} {x y : α → Bits} {n : α → ℕ}

def entry (w : Bits) (i : ℕ) := if (w.drop i).headD false then 1 else 0

theorem entry_num (hx : Word Γ x) (hi : Num Γ n) : Num Γ (fun a => entry (x a) (n a)) := by
  apply ((hx.drop hi).iteTop (Num.const Γ 1).ones (Num.const Γ 0).ones).congr
  intro a
  simp only [entry,apply_ite ones]

theorem equal_reports (s t : Bits) :
    (s.length = t.length ∧ ∀ i : Fin s.length, entry s i.val = entry t i.val) ↔ s = t := by
  constructor
  · rintro ⟨hl,h⟩
    apply List.ext_getElem hl
    intro i hi hj
    have hh := h ⟨i,hi⟩
    have hs : s.drop i = s[i] :: s.drop (i+1) := List.drop_eq_getElem_cons hi
    have ht : t.drop i = t[i] :: t.drop (i+1) := List.drop_eq_getElem_cons hj
    simp only [entry,hs,ht,List.headD_cons] at hh
    cases he : s[i] <;> cases hf : t[i] <;> simp_all
  rintro rfl
  exact ⟨rfl,fun _ => rfl⟩

theorem equal_num (hx : Word Γ x) (hy : Word Γ y) : Num Γ (fun a => bit (x a = y a)) := by
  let k := fun a => (x a).length
  let i := Num.finIndex Γ k
  have he := bit_forall (q := fun a j => entry (x a) j.val = entry (y a) j.val)
    hx.length (bit_eq_num (entry_num (hx.liftFin k) i) (entry_num (hy.liftFin k) i))
  exact (bit_and (bit_eq_num hx.length hy.length) he).congr fun a =>
    congrArg bit (propext (equal_reports _ _))

end GI.RAM.First.Quartic.Inflation.Affine.Principal
