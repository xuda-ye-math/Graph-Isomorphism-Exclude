module

public import GIMachine.First.Atom.Prime.Power
public import GIMachine.First.Atom.Prime.Cancel

@[expose] public section

/-!
# One step of the least-prime cofactor calculation

The work word contains a point counter, a least divisor and a
permutation. Recovering the full current power requires only a
bounded exponent, even when the partial product is very large.
-/

noncomputable section

namespace GI.RAM.First.Atom.Prime

open GI.Faithful (Perm)
open Formula

variable {n : ℕ} (g : Perm n)

def state (i : ℕ) :=
  Codec.nat.put i ++ (Codec.nat.put (product g i).minFac ++
    (Codec.permutation n).put (reduced g (product g i)))

theorem state_bound (i : ℕ) (hi : i ≤ n) :
    (state g i).length ≤ n+1+(n+2+(n+1)*(n+1)) := by
  rw [state,List.length_append,List.length_append,Codec.nat_length,Codec.nat_length,← pow_two]
  exact Nat.add_le_add (Nat.succ_le_succ hi)
    (Nat.add_le_add (Nat.succ_le_succ (small g i)) (Tables.Size.permutation le_rfl _))

theorem initial :
    state g 0 = Codec.nat.put 0 ++ (Codec.nat.put 1 ++ (Codec.permutation n).put g) := by
  simp [state,product,reduced]

theorem output (i : ℕ) : afterFields (state g i) 2 =
    (Codec.permutation n).put (reduced g (product g i)) := by
  rw [state,Restrict.after_succ,Restrict.after_one]

theorem update (i : ℕ) :
    let p := (product g i).minFac
    let h := reduced g (product g i)
    let k := period (h^p) i
    let q := combine p k.minFac
    Codec.nat.put (i+1) ++ (Codec.nat.put q ++ (Codec.permutation n).put (adjust h p k q))
      = state g (i+1) := by
  dsimp only
  rw [recover,combine_eq,adjust_eq,state,product]

variable {α : Type} {Γ : Context α} {d i p k q : α → ℕ} {f : (a : α) → Perm (d a)}

theorem combine_num (hp : Num Γ p) (hq : Num Γ q) :
    Num Γ (fun a => combine (p a) (q a)) :=
  hp.iteEq (Num.const _ 1) hq (hq.iteEq (Num.const _ 1) hp (hp.iteLe hq hp hq))

theorem adjust_word (hd : Num Γ d) (hf : Scan.Table Γ f)
    (hp : Num Γ p) (hk : Num Γ k) (hq : Num Γ q) :
    Scan.Table Γ (fun a => adjust (f a) (p a) (k a) (q a)) := by
  have h₁ := hf.power hd hk
  have h₂ := (hf.power hd hp).power hd (divide hk hq)
  apply (Word.iteEq hp hq h₁ h₂).congr
  intro a
  simp only [adjust,apply_ite (Codec.permutation _).put]

theorem step (hd : Num Γ d) (hw : Word Γ (fun a => state (f a) (i a))) :
    Word Γ (fun a => state (f a) (i a + 1)) := by
  have hi : Num Γ i := hw.headField.congr (fun a => field_zero _ _)
  have hp : Num Γ (fun a => (product (f a) (i a)).minFac) :=
    (hw.field (Num.const _ 1)).congr (fun a => by rw [state,field_succ,field_zero])
  have hf : Scan.Table Γ (fun a => reduced (f a) (product (f a) (i a))) :=
    (hw.afterFields (Num.const _ 2)).congr (fun a => output (f a) (i a))
  have hk := compute hd (hf.power hd hp) hi
  have hq := combine_num hp (factor hk (fun _ => period_pos _ _))
  exact ((hi.add (Num.const _ 1)).put.append
    (hq.put.append (adjust_word hd hf hp hk hq))).congr (fun a => update (f a) (i a))

end GI.RAM.First.Atom.Prime
