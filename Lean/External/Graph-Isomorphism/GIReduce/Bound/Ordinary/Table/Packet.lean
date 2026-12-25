module

public import GIReduce.Bound.Ordinary.Table.Adapter
public import GIReduce.Table.One.Size

@[expose] public section

/-!
# Size of both projected table packets

The table solver stores one combined permutation domain. Sending
the request on separate top and auxiliary domains repeats the outer
permutations and both sets of list headers.
-/

namespace GI.Faithful.Ordinary.Table

open GI.Tables

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G) (w : Tables.Question d G)

theorem inputs :
    s+1 ≤ w.measure R ∧ w.extra.degree+1 ≤ w.measure R ∧
    w.problem.q+1 ≤ w.measure R ∧ R.gens.length + w.extra.gens.length ≤ w.measure R ∧
    w.problem.left.generators.length ≤ w.measure R ^ 3 ∧
    w.problem.right.generators.length ≤ w.measure R ^ 3 := by
  have h : s + w.extra.degree + w.problem.q + 2 ≤ w.measure R :=
    w.problem.header (addAuxiliary R w.extra)
  have hu := w.problem.gens_le (addAuxiliary R w.extra)
  rw [w.base_once] at hu
  have hl := w.problem.lists_le (addAuxiliary R w.extra)
  exact ⟨by omega,by omega,by omega,hu,
    (Nat.le_add_right _ _).trans (hl.trans (Nat.le_self_pow (by decide) _)),
    (Nat.le_add_left _ _).trans (hl.trans (Nat.le_self_pow (by decide) _))⟩

theorem top_packet : (request R w).topQuestion.measure ≤ w.measure R^13 := by
  obtain ⟨hs,_,hq,hg,hl,hr⟩ := inputs R w
  apply Size.intersection _ (w.problem.min_measure (addAuxiliary R w.extra))
  · exact hs
  · exact hq
  · simp only [TopQuestion.packet,Short.topQuestion,request,top,cover,List.length_map]
    exact (Nat.le_add_right _ _).trans hg
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · simp only [TopQuestion.packet,Short.topQuestion,request,Faithful.Packet.rows,
      List.length_map,GeneratorCoset.project]
    exact hl
  · simp only [TopQuestion.packet,Short.topQuestion,request,Faithful.Packet.rows,
      List.length_map,GeneratorCoset.project]
    exact hr

theorem local_packet :
    16 + (request R w).localPacket.encode.length ≤ w.measure R^13 := by
  obtain ⟨_,hs,hq,hg,hl,hr⟩ := inputs R w
  apply Size.intersection _ (w.problem.min_measure (addAuxiliary R w.extra))
  · exact hs
  · exact hq
  · rw [Short.localPacket,List.length_map]
    exact (Nat.le_add_left _ _).trans hg
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · simp only [Short.localPacket,request,Faithful.Packet.rows,List.length_map,
      GeneratorCoset.project]
    exact hl
  · simp only [Short.localPacket,request,Faithful.Packet.rows,List.length_map,
      GeneratorCoset.project]
    exact hr

theorem length : (request R w).measure ≤ w.measure R^14 := by
  rw [Short.measure,Short.encode,List.length_append,← Nat.add_assoc]
  exact Size.plus ((by decide : 2 ≤ 16).trans (w.problem.min_measure _))
    (top_packet R w) ((Nat.le_add_left _ _).trans (local_packet R w))

def fee (e : ℕ) :=
  w.measure R^(3+e) + (request R w).measure^(8+e)

def exponent (e : ℕ) := max (3+e) (14*(8+e)) + 1

theorem fee_bound (e : ℕ) : fee R w e ≤ w.measure R^(exponent e) :=
  Size.plus ((by decide : 2 ≤ 16).trans (w.problem.min_measure _)) (le_refl _)
    ((Nat.pow_le_pow_left (length R w) _).trans_eq (pow_mul _ 14 (8+e)).symm)

end GI.Faithful.Ordinary.Table
