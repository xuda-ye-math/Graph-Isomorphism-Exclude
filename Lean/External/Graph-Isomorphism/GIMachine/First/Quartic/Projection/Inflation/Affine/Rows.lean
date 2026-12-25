module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Lifts
public import GIMachine.First.Listed.Pack.Word
public import GIReduce.Vector.Affine.Principal
public import GIReduce.Table.Encoding

@[expose] public section

/-!
# Finite coordinate data of an affine frame

A row gives all the tests of one vector, in the original order.  The
columns may be dependent.  A generator contributes its permutation,
its displacement, and the images of all the given spanning rows.
The group and the vector space need no enumeration.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula Image GI.Faithful GI.FiniteAlgebra GI.Vector.Affine GI.Tables

section Rows

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (c : Coordinates (ZMod p) V)

def values (x : V) := c.tests.map fun f => (f x).val

def row (x : V) := Codec.nat.list.put (values c x)

def rows (l : List V) := Codec.nat.list.list.put (l.map (values c))

theorem values_injective : Function.Injective (values c) := by
  intro x y he
  apply sub_eq_zero.mp
  apply c.separates
  intro f hf
  rw [map_sub, sub_eq_zero]
  have hm := List.map_inj_left.mp he f hf
  exact (ZMod.natCast_zmod_val (f x)).symm.trans
    ((congrArg (Nat.cast : ℕ → ZMod p) hm).trans (ZMod.natCast_zmod_val _))

theorem row_bound {n : ℕ} (hn : 2 ≤ n) (hp : p ≤ n) (ht : c.tests.length ≤ n) (x : V) :
    (row c x).length ≤ n^3 := by
  apply Size.list Codec.nat _ hn (Size.one (by rw [values,List.length_map]; exact ht))
    (le_refl 1)
  intro y hy
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hy
  rw [Codec.nat_length]
  exact Size.one ((ZMod.val_lt _).trans_le hp)

theorem rows_bound {n : ℕ} (hn : 2 ≤ n) (hp : p ≤ n) (ht : c.tests.length ≤ n)
    (l : List V) (hl : l.length ≤ n) : (rows c l).length ≤ n^5 := by
  apply Size.list Codec.nat.list _ hn (Size.one (by rw [List.length_map]; exact hl))
    (by decide : 1 ≤ 3)
  intro y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  exact row_bound c hn hp ht x

end Rows

section Frame

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (M : GI.Vector.Affine.Frame.{0,0,0} p P d)

def images (g : M.G) := M.coords.gens.map (M.action.act g)

def matrices := Codec.nat.list.list.list.put
  (M.gens.map fun g => (images M g).map (values M.coords))

theorem matrices_bound {n : ℕ} (hn : 2 ≤ n) (hp : p ≤ n) (hw : M.width ≤ n)
    (hg : M.gens.length ≤ n) : (matrices M).length ≤ n^7 := by
  apply Size.list Codec.nat.list.list _ hn (Size.one (by rw [List.length_map]; exact hg))
    (by decide : 1 ≤ 5)
  intro y hy
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hy
  exact rows_bound M.coords hn hp (le_trans (le_max_right _ _) hw) _
    (by rw [images,List.length_map]; exact le_trans (le_max_left _ _) hw)

variable {M} {m : ℕ} (u : M.G →* Perm m) (x : Job M)

def packet :=
  let perms := (Codec.permutation m).list.put (M.gens.map u)
  let basis := rows M.coords M.coords.gens
  let offsets := rows M.coords (M.gens.map x.f)
  Codec.nat.put p ++ (Codec.nat.put m ++ (Codec.nat.put M.coords.tests.length ++
    (Driver.frame perms ++ (Driver.frame basis ++ (Driver.frame offsets ++
      (Driver.frame (matrices M) ++ row M.coords x.target))))))

theorem frame_bound {w : Bits} {n k : ℕ} (hn : 2 ≤ n) (hw : w.length ≤ n^k) :
    (Driver.frame w).length ≤ n^(k+2) := by
  rw [Driver.frame_length,two_mul]
  exact Size.add hn (Size.add hn hw hw) (Nat.one_le_pow _ _ (by omega))

theorem packet_bound {n : ℕ} (hn : 2 ≤ n) (hp : p+1 ≤ n) (hm : m+1 ≤ n)
    (hw : M.width+1 ≤ n) (hg : M.gens.length ≤ n) : (packet u x).length ≤ n^16 := by
  have hc : p ≤ n := by omega
  have hr : M.coords.gens.length ≤ n := (le_max_left _ _).trans ((Nat.le_succ _).trans hw)
  have ht : M.coords.tests.length+1 ≤ n :=
    (Nat.succ_le_succ (le_max_right _ _)).trans hw
  have hl : M.coords.tests.length ≤ n := by omega
  have perm := Size.list (Codec.permutation m) (M.gens.map u) hn
    (Size.one (by rw [List.length_map]; exact hg)) (by decide : 1 ≤ 2)
    (fun g _ => Size.permutation hm g)
  have basis := rows_bound M.coords hn hc hl _ hr
  have offsets := rows_bound M.coords hn hc hl (M.gens.map x.f) (by rw [List.length_map]; exact hg)
  have acts := matrices_bound M hn hc ((Nat.le_succ _).trans hw) hg
  have goal := row_bound M.coords hn hc hl x.target
  simp only [packet,List.length_append,Codec.nat_length]
  exact Size.plus hn (Size.one hp) (Size.plus hn (Size.one hm) (Size.plus hn (Size.one ht)
    (Size.plus hn (frame_bound hn perm) (Size.plus hn (frame_bound hn basis)
      (Size.plus hn (frame_bound hn offsets) (Size.plus hn (frame_bound hn acts) goal))))))

end Frame

section Build

variable {α : Type} {Γ : Context α} {X : α → Type} {Y : Type}

theorem collect (c : Codec Y) (l : ∀ a, List (X a)) (f : ∀ a, X a → Y)
    (hl : Num Γ (fun a => (l a).length))
    (hf : Word (Γ.bindFin fun a => (l a).length)
      (fun z => c.put (f z.1 ((l z.1).get z.2)))) :
    Word Γ (fun a => c.list.put ((l a).map (f a))) := by
  have body := Restrict.flatMap_word (l := l) (f := fun a y => c.put (f a y)) hl hf
  apply (hl.put.append body).congr
  intro a
  simp only [Codec.list,List.length_map,List.flatMap_map]

end Build
end GI.RAM.First.Quartic.Inflation.Affine
