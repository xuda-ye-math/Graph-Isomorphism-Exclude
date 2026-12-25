module

public import GIMachine.Window.Table
public import GIMachine.Stacks.Compiler
public import GraphIso.GroupOps.Interface

@[expose] public section

/-!
# The closed procedure's wire format

The alphabet, tag widths, numeral digits and order of array entries
are taken from the compiled external procedure. These identities work
in both directions, for building requests and decoding replies.
-/

namespace GI.RAM.Window

open Stacks GraphIso GraphIso.Cost GraphIso.TM

theorem pack_append (u v : List Sym) :
    Compiler.alphabet.pack (u ++ v) =
      Compiler.alphabet.pack u ++ Compiler.alphabet.pack v := List.flatMap_append

theorem pack_bits (xs : Bits) :
    Compiler.alphabet.pack (bits xs) = xs.flatMap (fun b => Codec.nat.put b.toNat) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [bits,List.map_cons,Book.pack_cons,List.flatMap_cons]
    unfold bits at ih
    rw [ih]
    cases b <;> rfl

theorem wire_nat (n : ℕ) : Compiler.wire .nat n = numeral n := by
  rw [Compiler.wire,ser,pack_append,pack_bits]
  rfl

theorem wire_pair {a b : Ty} (x : a.denote) (y : b.denote) :
    Compiler.wire (.prod a b) (x,y) = Compiler.wire a x ++ Compiler.wire b y :=
  pack_append (ser a x) (ser b y)

theorem wire_nil (a : Ty) : Compiler.wire (.list a) [] = Codec.nat.put 10 := rfl

theorem wire_cons {a : Ty} (x : a.denote) (xs : List a.denote) :
    Compiler.wire (.list a) (x :: xs) =
      Codec.nat.put 11 ++ (Compiler.wire a x ++ Compiler.wire (.list a) xs) := by
  rw [Compiler.wire,ser_list,serElems_cons,List.cons_append,Book.pack_cons,
    List.append_assoc,pack_append]
  rfl

theorem wire_list (a : Ty) (xs : List a.denote) :
    Compiler.wire (.list a) xs = tagged 10 (Compiler.wire a) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [wire_cons,tagged_cons,ih]

theorem wire_array (xs : Array ℕ) : Compiler.wire (.array .nat) xs = row xs.toList := by
  change Compiler.wire (.list .nat) xs.toList.reverse = _
  rw [wire_list,show Compiler.wire .nat = numeral from funext wire_nat]
  rfl

theorem wire_perm {n : ℕ} (p : Table n) :
    Compiler.wire Ty.perm (PermData.ofPerm p) = both p := by
  rw [PermData.ofPerm,wire_pair,wire_array,wire_array,Array.toList_ofFn,Array.toList_ofFn]
  rfl

theorem wire_gens {n : ℕ} (ps : List (Table n)) :
    Compiler.wire Ty.gens (ps.map PermData.ofPerm) = tagged 10 both ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons,wire_cons,tagged_cons,wire_perm,ih]

end GI.RAM.Window
