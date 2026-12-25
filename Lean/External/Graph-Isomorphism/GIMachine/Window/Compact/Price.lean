module

public import GIMachine.Window.Compact.Fold
public import GIReduce.Bound.Window.Width

@[expose] public section

/-!
# Polynomial price for the closed compression trace

The degree and list length are independent parameters. The same price
also covers the two serialized values used in the stack simulation.
-/

namespace GI.RAM.Window.Compact

open GraphIso GraphIso.Cost GraphIso.TM
open GI.Faithful.Window.Closed

variable {n : ℕ}

def width (n m : ℕ) := permSize n + (n+1 + (m*(permSize n + 1) + 1))

theorem input_length (ps : List (Table n)) (p : Table n) :
    (ser Input (instanceData ps p)).length ≤ width n ps.length := by
  change (ser Ty.perm (PermData.ofPerm p) ++ (ser .nat n ++ (ser Ty.gens (rows ps) ++
    []))).length ≤ _
  rw [List.append_nil,List.length_append,List.length_append]
  have hg := gens_size (rows_valid ps)
  rw [rows_length] at hg
  exact Nat.add_le_add (perm_size (PermData.valid_ofPerm p)) (Nat.add_le_add (nat_size n) hg)

theorem short_length (ps : List (Table n)) : (compressGenerators ps).length ≤ ps.length :=
  (compressWith_sublist groupMember ps).length_le

theorem short_count (ps : List (Table n)) : (compressGenerators ps).length ≤ n*n := by
  have h := compressGenerators_length (MonoidHom.id (Table n)) Function.injective_id ps
  rwa [Nat.card_fin] at h

theorem output_length (ps : List (Table n)) (p : Table n) :
    (ser Output (replyData (compressGenerators ps) p)).length ≤ width n ps.length + 1 := by
  change (Sym.tag Tag.some :: ser Input (instanceData (compressGenerators ps) p⁻¹)).length ≤ _
  rw [List.length_cons]
  apply Nat.add_le_add_right
  apply (input_length _ _).trans
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (short_length ps)) _) _) _

def estimate (n m : ℕ) := 300 * (n+1)^6 * (m+1)^2

theorem estimate_mono {m k : ℕ} (h : m ≤ k) : estimate n m ≤ estimate n k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _)

theorem total_le (n m : ℕ) :
    bill n m + width n m + (width n m + 1) + 1 ≤ estimate n m := by
  unfold bill width estimate allowance permSize
  ring_nf
  omega

theorem trace (ps : List (Table n)) (p : Table n) :
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote) (entry Ty.denote (instanceData ps p))
        (replyData (compressGenerators ps) p) tr ∧
      tr.localCost + (ser Input (instanceData ps p)).length +
        (ser Output (replyData (compressGenerators ps) p)).length + 1 ≤ estimate n ps.length := by
  obtain ⟨tr,hr,hu,_⟩ := runs_entry ps p
  rw [Trace.cost_empty] at hu
  exact ⟨tr,hr,(Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add hu (input_length ps p)) (output_length ps p)) 1).trans (total_le _ _)⟩

end GI.RAM.Window.Compact
