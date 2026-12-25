module

public import GIMachine.First.Listed.Pack.Word
public import GIMachine.First.Restrict.Single
public import GIReduce.Table.StringSize

@[expose] public section

/-!
# Uniform finite-bit program for assembling the listed trials

The raw block already carries the arity in unary. This bounds the
length of every additional child permutation, even for a long list of
lifts. The polynomial and the program family are independent of the
ambient groups, the actions and the chosen block.
-/

namespace GI.RAM.First.Listed.Pack

open GI.Faithful GI.Tables Formula

theorem size {p q : ℕ} (xs : Columns p q) (v : Blocks.Raw p q) :
    (query xs v).length + 1 ≤ (16 + p + xs.length + v.encode.length)^6 := by
  let n := 16 + p + xs.length + v.encode.length
  have hq : q+1 ≤ v.encode.length := by
    rw [Blocks.Raw.encode,List.length_append,List.length_append,Codec.nat_length q]
    omega
  have hn : 2 ≤ n := by unfold n; omega
  have h₁ := Size.columns hn (show p+1 ≤ n by unfold n; omega)
    (show q+1 ≤ n by unfold n; omega) xs (by unfold n; omega)
  have h₂ : v.encode.length+1 ≤ n^5 :=
    (show v.encode.length+1 ≤ n by unfold n; omega).trans (Nat.le_self_pow (by decide) _)
  rw [query,List.length_append,add_assoc]
  exact (Nat.add_le_add h₁ h₂).trans (by
    rw [← two_mul,pow_succ' n 5]
    exact Nat.mul_le_mul_right _ hn)

theorem available : Nonempty Packer := by
  obtain ⟨P,A,b,run⟩ := Restrict.single_program (build_word (Restrict.input id))
  refine ⟨P,fun _ => A,6*b,?_⟩
  intro k G inst d p n m ρ σ R L a c u l s _ high
  have step := run k (source R L a c u l) s high
  simp only [id_eq,build_eq] at step
  have hs := size (pairs R L a l) (Blocks.raw R L a c u)
  have he : (pairs R L a l).length = l.length := List.length_map _
  rw [he] at hs
  have h := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hs b)
  rw [← Nat.pow_mul] at h
  exact step.mono h

noncomputable def packer : Packer := Classical.choice available

end GI.RAM.First.Listed.Pack
