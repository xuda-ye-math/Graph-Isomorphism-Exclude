module

public import Isomorphism.First.Quartic.Terminal.History

@[expose] public section

/-!
# Polynomial length of each row state

The cache contains at most W entries. The uniform answer bound uses
compression on the original point set, also after a request.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.Board

open GI.RAM GI.RAM.First.Labels GI.RAM.Formula GI.Tables

def bound (n : ℕ) := 4*n + n*n^7 + 3

theorem poly : Poly bound := by
  have h : Poly (fun n => n^7) := by
    refine ⟨1,7,fun n => ?_⟩
    rw [one_mul]
    exact Nat.pow_le_pow_left (by omega) _
  exact (((Poly.const 4).mul Poly.input).add (Poly.input.mul h)).add (Poly.const 3)

variable (T : Board)

theorem tape_length (j : ℕ) : (T.tape j).length =
    (T.m - j + 1) + (2*T.base.length + 1 + (T.memo (T.cache j)).length) := by
  rw [tape,List.length_append,Codec.nat_length,pair_length]

theorem size (n : ℕ) (hn : T.D.B.N ≤ n) (hx : (T.tape 0).length ≤ n) :
    T.m ≤ bound n ∧ ∀ j, j ≤ T.m → (T.tape j).length ≤ bound n := by
  rw [T.tape_length,Nat.sub_zero] at hx
  have hb : T.base.length ≤ n := by omega
  have hw : 2^T.m ≤ n := by
    apply T.room.trans
    rw [base,pair_length,List.length_append,List.length_append,Codec.nat_length,
      Codec.nat_length] at hb
    omega
  unfold bound
  refine ⟨by omega,fun j _ => ?_⟩
  have h := T.memo_length (T.cache j) (T.small_cache j)
  have hi := Nat.mul_le_mul hw (Nat.pow_le_pow_left hn 7)
  rw [T.tape_length]
  omega

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.Board
