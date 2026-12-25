module

public import GIReduce.Bound.Window.Trace

@[expose] public section

/-!
# Sizes of serialized string data

The bounds charge both directions of every permutation array, one
constructor per list cell and an end marker. Each numeral is charged
its value plus one, which also bounds the binary representation.
-/

namespace GI.Faithful.Window.Closed

open GraphIso GraphIso.Cost GraphIso.TM

theorem list_size (a : Ty) (s : List a.denote) (b : ℕ)
    (hs : ∀ x ∈ s, (ser a x).length ≤ b) :
    (ser (.list a) s).length ≤ s.length * (b+1) + 1 := by
  rw [ser_list,List.length_append,length_serElems]
  have h := List.sum_le_length_nsmul (s.map fun x => (ser a x).length + 1) (b+1) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact Nat.add_le_add_right (hs x hx) 1)
  rw [List.length_map,smul_eq_mul] at h
  exact Nat.add_le_add_right h 1

theorem array_size (a : Ty) (s : Array a.denote) (b : ℕ)
    (hs : ∀ x ∈ s.toList, (ser a x).length ≤ b) :
    (ser (.array a) s).length ≤ s.size * (b+1) + 1 := by
  have h := list_size a s.toList.reverse b fun x hx => hs x (List.mem_reverse.mp hx)
  rw [List.length_reverse,Array.length_toList] at h
  exact h

theorem nat_size (n : ℕ) : (ser .nat n).length ≤ n+1 := by
  simpa only [ser,bits,List.length_append,List.length_map,List.length_singleton]
    using Nat.add_le_add_right (length_toBits_le n) 1

theorem row_size {n : ℕ} (s : Array ℕ) (hn : s.size = n)
    (hs : ∀ i < n, GraphIso.get s i < n) :
    (ser (.array .nat) s).length ≤ n*(n+1)+1 := by
  refine (array_size .nat s n ?_).trans (by rw [hn])
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  have hi' : i < s.size := by simpa only [Array.length_toList] using hi
  have ht := hs i (hi'.trans_eq hn)
  rw [Array.getElem_toList]
  apply (nat_size _).trans
  simpa [GraphIso.get, Array.getD,hi'] using ht

def permSize (n : ℕ) := 2 * (n*(n+1)+1)

theorem perm_size {n : ℕ} {g : PermData} (hg : g.Valid n) :
    (ser Ty.perm g).length ≤ permSize n := by
  change (ser (.array .nat) g.1 ++ ser (.array .nat) g.2).length ≤ _
  rw [List.length_append,permSize,two_mul]
  exact Nat.add_le_add (row_size _ hg.size_fwd hg.fwd_lt) (row_size _ hg.size_inv hg.inv_lt)

theorem gens_size {n : ℕ} {s : GensData} (hs : GensData.AllValid n s) :
    (ser Ty.gens s).length ≤ s.length * (permSize n + 1) + 1 :=
  list_size Ty.perm s _ fun _ hx => perm_size (hs _ hx)

theorem mask_size (n : ℕ) :
    (ser Ty.win (Bridge.mask n)).length ≤ n*(n+1)+1 + (n*2+1) := by
  have hm := Bridge.mask_valid n
  change (ser (.list .nat) (Bridge.mask n).1 ++ ser (.array .bool) (Bridge.mask n).2).length ≤ _
  rw [List.length_append]
  apply Nat.add_le_add
  · have h := list_size .nat (Bridge.mask n).1 n fun i hi =>
      (nat_size i).trans (hm.lt i hi)
    rw [show (Bridge.mask n).1 = List.range n from rfl, List.length_range] at h
    exact h
  · have h := array_size .bool (Bridge.mask n).2 1 fun _ _ => le_rfl
    rw [hm.size_mask] at h
    exact h

theorem colour_size (q : Task) :
    (ser Ty.str (Bridge.colours q)).length ≤ q.n*3+1 := by
  have hn : (Bridge.colours q).size = q.n := by simp [Bridge.colours]
  refine (array_size .nat (Bridge.colours q) 2 ?_).trans (by rw [hn])
  intro x hx
  have hx' : x ∈ Bridge.colours q := by simpa using hx
  obtain ⟨i,rfl⟩ := Array.mem_ofFn.mp hx'
  exact (nat_size _).trans (Nat.add_le_add_right (Bool.toNat_le _) 1)

end GI.Faithful.Window.Closed
