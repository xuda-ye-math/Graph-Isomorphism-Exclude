module

public import GIE.Machine.For

@[expose] public section

/-! # Producing a large loop bound without advice

The program reads the base and exponent from the original word. The
external estimate on the final power is used only in the cost proof. -/

namespace GIE.Machine.Power

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels GI.LogSquared.Feedback

universe u
variable {ι : Type u} {x : ι → Bits} {N d b m : ι → ℕ} {k : ℕ}

def tape (x : Bits) (b m j : ℕ) : Bits :=
  decide (j < m) :: (Codec.nat.put j ++ (Codec.nat.put (b^j) ++ x))

variable {α : Type} {Γ : Context α} {f : α → ι} {j : α → ℕ}

theorem write (hm : Count x m) (hx : Word Γ (fun i => x (f i))) (hj : Num Γ j)
    (hp : Num Γ (fun i => b (f i) ^ j i)) :
    Word Γ (fun i => tape (x (f i)) (b (f i)) (m (f i)) (j i)) := by
  apply ((Word.iteLt hj (hm f hx) (Word.bit Γ true) (Word.bit Γ false)).append
    (hj.put.append (hp.put.append hx))).congr
  intro i
  split <;> rename_i h <;> simp [tape,h]

theorem read (w : Word Γ (fun i => tape (x (f i)) (b (f i)) (m (f i)) (j i))) :
    Num Γ j ∧ Word Γ (fun i => Codec.nat.put (b (f i)^j i) ++ x (f i)) :=
  readNat ((w.drop (Num.const _ 1)).congr fun _ => rfl)

theorem grow (hb : Count x b) (hm : Count x m) (pos : ∀ i, 0 < b i)
    (base : Paid N d (fun i => (x i).length)) (cap : Paid N d (fun i => b i ^ m i)) :
    Implements k N d x (fun i => Codec.nat.put (b i ^ m i) ++ x i) := by
  let w i j := tape (x i) (b i) (m i) j
  have start : Transform x (fun i => w i 0) := by
    intro α Γ e h
    apply write (f := e) hm h (Num.const _ 0)
    exact (Num.const _ 1).congr fun _ => (pow_zero _).symm
  have cost := hm.paid base
  have len : Paid (fun z : Positions m => N z.1) (fun z => d z.1)
      (fun z => (w z.1 z.2.val).length) := by
    apply (pull_paid (((base.add cost).add cap).add (.const _ _ 3))
      (fun q : Positions m => q.1)).mono
    intro z
    have v := Nat.pow_le_pow_right (pos z.1) z.2.isLt.le
    have r := z.2.isLt
    simp only [w,tape,List.length_cons,List.length_append,Codec.nat_length]
    omega
  have next : Transform (fun z : Positions m => w z.1 z.2.val)
      (fun z => w z.1 (z.2.val+1)) := by
    intro α Γ e h
    obtain ⟨hi,rest⟩ := read (f := fun i => (e i).1) (j := fun i => (e i).2.val) h
    obtain ⟨p,t⟩ := readNat rest
    apply write (f := fun i => (e i).1) hm t (hi.add (.const _ 1))
    exact (p.mul (hb (fun i => (e i).1) t)).congr fun _ => (pow_succ _ _).symm
  have loop := iterate (w := w) cost (transform (k := k) next len)
    (fun _ _ h => decide_eq_true h) (fun _ => decide_eq_false (lt_irrefl _))
  have a := compose (transform start base) loop
  refine compose a (transform ?_ (output_paid a base))
  intro α Γ e h
  exact (read (f := e) (j := fun i => m (e i)) h).2

end GIE.Machine.Power
