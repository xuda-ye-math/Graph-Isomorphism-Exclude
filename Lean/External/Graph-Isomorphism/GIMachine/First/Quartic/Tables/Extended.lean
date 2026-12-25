module

public import GIMachine.First.Scan.Columns
public import GIMachine.First.Cap.Log
public import GIReduce.Table.Fixed.Power.Presentation

@[expose] public section

/-!
# Exact size of the enlarged presentation

Each redundant identity adds its two permutation tables and one bit
to the unary generator count. The existing packet already includes
all other fields, so the program need never materialize the padding.
-/

namespace GI.RAM.First.Quartic.Transitive

open GI.Faithful (Numbered)
open GI.Tables Formula

theorem padded {d p : ℕ} {G : Type} [Group G] (R : Numbered d p G)
    (t : GI.Tables.Input G) (k : ℕ) :
    t.measure (Fixed.Power.extend R k) =
      t.measure R + k * (1 + ((Packet.columnCodec p t.rows).put 1).length) := by
  induction k with
  | zero =>
    simp only [Fixed.Power.extend,List.replicate_zero,List.nil_append,Nat.zero_mul,Nat.add_zero]
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,← ih]
    simp only [Input.measure,Input.packet,Packet.encode,Packet.codec,Codec.pair,Codec.list,
      Fixed.Power.extend,List.replicate_succ,List.cons_append,List.map_cons,map_one,
      List.flatMap_cons,List.length_append,List.length_cons,Codec.nat_length]
    omega

theorem measure {α : Type} {Γ : Context α} {d p : α → ℕ} {G : α → Type}
    [∀ i, Group (G i)] (R : ∀ i, Numbered (d i) (p i) (G i))
    (t : ∀ i, GI.Tables.Input (G i))
    (h : Word Γ (fun i => ((t i).packet (R i)).encode)) :
    Num Γ (fun i => (t i).measure (Fixed.Power.presentation (R i) (t i) 13)) := by
  have hp : Num Γ p := Restrict.degree_num h
  have hn : Num Γ (fun i => (t i).rows) := Restrict.rows_num h
  have original : Num Γ (fun i => (t i).measure (R i)) := (Num.const _ 16).add h.length
  have extra := (Num.const _ 1).add (Scan.Record.identity hp hn).word.length
  exact (original.add ((Cap.fixed_power original 14).mul extra)).congr
    (fun i => (padded (R i) (t i) ((t i).measure (R i) ^ 14)).symm)

end GI.RAM.First.Quartic.Transitive
