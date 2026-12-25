module

public import GIMachine.First.Quartic.LabelStack.Layout
public import GIMachine.First.Stage.Price

@[expose] public section

/-!
# Uniform local width of all recursive states

The width accounts for one pending batch and its ordered answer
accumulator. Suspended continuations live in the separate stack and
are charged at their own push and pop.
-/

namespace GI.RAM.First.Quartic.LabelStack

open Formula Labels

def width (n : ℕ) :=
  4 * (15*n+9+n^15 + n^2*(2*n^15+1) + n^2*(2*n^7+1)) + 10

theorem width_poly : Poly width := by
  have batch (k : ℕ) : Poly (fun n => n^2*(2*n^k+1)) :=
    (Stage.power Poly.input 2).mul (((Poly.const 2).mul (Stage.power Poly.input k)).add (Poly.const 1))
  have context := (((Poly.const 15).mul Poly.input).add (Poly.const 9)).add
    (Stage.power Poly.input 15)
  exact ((Poly.const 4).mul ((context.add (batch 15)).add (batch 7))).add (Poly.const 10)

variable {n : ℕ} {h a b c d t s : Bits}

theorem start_size (hh : h.length ≤ n) (hd : d.length ≤ n) (ht : t.length ≤ n^15) :
    (start (pair h (pair d t))).length ≤ width n := by
  rw [width,start,List.length_cons,List.length_cons,pair_length,pair_length]
  omega

theorem template_size (hh : h.length ≤ n) (hd : d.length ≤ n) :
    (template h d).length ≤ 4*n+2 := by
  rw [template_length]
  omega

theorem group_saved_size (hh : h.length ≤ n) (hb : b.length ≤ n)
    (hd : d.length ≤ n) (ht : t.length ≤ n^15) {p : ℕ} (hp : p+1 ≤ n) :
    (groupSaved h b (Codec.nat.put p ++ pair d t)).length ≤ 11*n+7+n^15 := by
  rw [groupSaved,List.length_cons,pair_length,template_length,List.length_append,Codec.nat_length,
    pair_length]
  omega

theorem refine_saved_size (hh : h.length ≤ n) :
    (refineSaved h).length ≤ 11*n+7+n^15 := by
  rw [refineSaved,List.length_cons]
  omega

theorem group_parts (hp : (LabelScheme.groupWord d a b).length ≤ n) :
    d.length ≤ n ∧ a.length ≤ n ∧ b.length ≤ n := by
  rw [LabelScheme.groupWord,List.length_append,Codec.nat_length,pair_length,pair_length] at hp
  omega

theorem refine_part (hp : (LabelScheme.refineWord d c).length ≤ n) : c.length ≤ n := by
  rw [LabelScheme.refineWord,List.length_append,Codec.nat_length,pair_length] at hp
  omega

theorem pair_parts (h : (pair a b).length ≤ n) : a.length ≤ n ∧ b.length ≤ n := by
  rw [pair_length] at h
  omega

theorem batch_size {I : Type} (x y : I → Bits) (l : List I)
    (hs : s.length ≤ 11*n+7+n^15) (hh : h.length ≤ 4*n+2) (hl : l.length ≤ n^2)
    (hx : ∀ i ∈ l, (x i).length ≤ n^15) (hy : ∀ i ∈ l, (y i).length ≤ n^7) :
    footprint s h [] (frames x l) (frames y l) ≤ width n := by
  have hx' := (frames_bound x l _ hx).trans (Nat.mul_le_mul_right _ hl)
  have hy' := (frames_bound y l _ hy).trans (Nat.mul_le_mul_right _ hl)
  rw [footprint,width,List.length_nil]
  omega

end GI.RAM.First.Quartic.LabelStack
