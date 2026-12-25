module

public import GIReduce.Bound.Ordinary.Matching.Compress
public import GIReduce.Table.StringSize

@[expose] public section

/-!
# Packet size and local charges for projected matching

The width covers both permutation lists and the original point set.
By compression, every list entering a sift after a table reply is
also polynomially bounded, including on invalid replies.
-/

namespace GI.Faithful.Ordinary.Matching.Problem

open GI.Tables

variable {G : Type} [Group G] {d m s n : ℕ} (x : Problem d m s n G)

def width := max 16 (max (m+1) (max (s+1) (max (n+1) x.coset.generators.length)))

theorem large : 16 ≤ x.width := le_max_left _ _

theorem width_le {N : ℕ} (h : 16 ≤ N) (hm : m+1 ≤ N) (hs : s+1 ≤ N)
    (hn : n+1 ≤ N) (hg : x.coset.generators.length ≤ N) : x.width ≤ N :=
  max_le h (max_le hm (max_le hs (max_le hn hg)))

theorem input : m+1 ≤ x.width ∧ s+1 ≤ x.width ∧ n+1 ≤ x.width ∧
    x.coset.generators.length ≤ x.width := by
  unfold width
  omega

theorem table_size : x.table.measure x.numbered ≤ x.width^14 := by
  obtain ⟨_,hs,hn,hg⟩ := x.input
  exact string_size _ _ _ _ x.large hs
    ((Nat.succ_le_succ x.layer.count_le).trans hn) (x.gens_length.le.trans hg)

theorem pull_size (a : Answer x.Q) {z : GeneratorCoset G} (hz : x.pull a = some z) :
    z.generators.length ≤ x.width^6 := by
  obtain ⟨hm,hs,_,hg⟩ := x.input
  have h : 2 ≤ x.width := (by decide : 2 ≤ 16).trans x.large
  apply le_trans (x.pull_length a hz)
  exact Size.plus h (Nat.pow_le_pow_left (le_of_lt hs) 2)
    (Size.plus h (Size.one hg)
      (Size.mul (Size.add h (Size.one (le_of_lt hs)) (Size.one (le_of_lt hm)))
        (Size.add h (Size.one (le_of_lt hm)) (Size.one (le_of_lt hs)))))

def fee (e : ℕ) := x.width^(16+e) + (x.table.measure x.numbered)^(6+e)

def exponent (e : ℕ) := max (16+e) (14*(6+e)) + 1

theorem fee_bound (e : ℕ) : x.fee e ≤ x.width^(exponent e) :=
  Size.plus ((by decide : 2 ≤ 16).trans x.large) (le_refl _)
    ((Nat.pow_le_pow_left x.table_size _).trans_eq (pow_mul _ 14 (6+e)).symm)

end GI.Faithful.Ordinary.Matching.Problem
