module

public import GIMachine.First.Atom.Prime.Period
public import GIMachine.First.Atom.Prime.Arithmetic
public import GIMachine.Graph.Rooted.Formula.Iterate
public import GIReduce.Table.Encoding

@[expose] public section

/-!
# Computing small powers and point periods

Repeated multiplication only stores a single additional permutation.
Point periods are found by bounded search over the positive exponents.
The expression is total for indices outside the point domain.
-/

namespace GI.RAM.First

open GI.Faithful (Perm)
open Formula

variable {α : Type} {Γ : Context α} {n m : α → ℕ} {g : (a : α) → Perm (n a)}

theorem Scan.Table.power (hg : Scan.Table Γ g) (hn : Num Γ n) (hm : Num Γ m) :
    Scan.Table Γ (fun a => (g a)^(m a)) := by
  let v := fun a k => (Codec.permutation (n a)).put ((g a)^k)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  let h := hn.add (Num.const _ 1)
  refine Word.iterate (v := v) ?_ hm ?_ (h.mul h) ?_
  · exact Word.congr (Scan.Table.identity hn) (fun _ => by simp [v])
  · have hf : Num Δ (fun z => n z.1) := hn.pull Prod.fst some (fun _ _ => rfl)
    have h₁ : Scan.Table Δ (fun z => g z.1) := Word.pull hg Prod.fst some (fun _ _ => rfl)
    have h₂ : Scan.Table Δ (fun z => g z.1 ^ z.2) := Word.input Δ none
    exact Word.congr (h₂.mul h₁ hf) (fun _ => by simp only [v,pow_succ])
  intro a k _
  rw [← pow_two]
  exact Tables.Size.permutation le_rfl _

namespace Atom.Prime

def test {n : ℕ} (g : Perm n) (i k : ℕ) :=
  if k = 0 then 0 else if i < n then (if Scan.value (g^k) i = i then 1 else 0) else 1

theorem test_eq {n : ℕ} (g : Perm n) (i k : ℕ) :
    test g i k = 1 ↔ 0 < k ∧ period g i ∣ k := by
  by_cases hi : i < n
  · have e := Scan.value_eq (g^k) ⟨i,hi⟩
    change Scan.value (g^k) i = _ at e
    have eq : ((g^k) ⟨i,hi⟩).val = i ↔ period g i ∣ k :=
      Fin.val_inj.trans (fixes g ⟨i,hi⟩ k)
    by_cases h : k = 0 <;> simp [test,hi,e,eq,Nat.pos_iff_ne_zero,h]
  simp [test,hi,period,Nat.pos_iff_ne_zero]

theorem period_eq {n : ℕ} (g : Perm n) (i : ℕ) :
    Parent.locate (n+2) (test g i) 1 = period g i := by
  refine Parent.locate_first ⟨period g i,Nat.lt_succ_of_le (period_le g i)⟩
    ((test_eq g i _).mpr ⟨period_pos g i,dvd_rfl⟩) ?_
  intro k hk he
  have h := (test_eq g i k).mp he
  exact hk.not_ge (Nat.le_of_dvd h.1 h.2)

theorem compute (hn : Num Γ n) (hg : Scan.Table Γ g) (hi : Num Γ m) :
    Num Γ (fun a => period (g a) (m a)) := by
  have h : Scan.Table Γ.bind (fun z => g z.1) := Word.lift hg
  let k := Num.index Γ
  let zero := Num.const Γ.bind 0
  let one := Num.const Γ.bind 1
  have fixed := ((h.power hn.lift k).read hi.lift).iteEq hi.lift one zero
  have hx : Num Γ.bind (fun z => test (g z.1) (m z.1) z.2) := k.iteEq zero zero (hi.lift.iteLt hn.lift fixed one)
  exact (locate (hn.add (Num.const _ 2)) hx (Num.const _ 1)).congr (fun a => period_eq (g a) (m a))

end Atom.Prime

end GI.RAM.First
