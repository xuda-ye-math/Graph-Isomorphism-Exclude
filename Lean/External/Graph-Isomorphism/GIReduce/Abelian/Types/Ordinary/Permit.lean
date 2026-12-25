module

public import GIReduce.Abelian.Types.Ordinary.Run
public import GIReduce.Abelian.Types.TraceBounds

@[expose] public section

/-!
# Size of the single table on the actual top

The table entries may contain as many generators as the square of
the old permutation degree. Their generators need not be short on
the top. The packet still fits the available-table allowance.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport

abbrev LinearTable := Tables.Input (q.top F).range

variable (I : q.LinearTable F)

def Permitted : Prop :=
  I.measure (q.orbitNumbered F he) ≤ (Matching.packet Available.extent).eval
    (Scales.mk d).P j.measure

theorem permit_table (ht : TopShort q.leaf.frame (q.gamma F)
    q.leaf.simple q.leaf.positive I) :
    q.Permitted F he I := by
  have hz := q.leaf.size
  let n := (j.single hd).measure
  have h₂ : 2 ≤ n := (by decide : 2 ≤ 16).trans hz.large
  have hl : 16 ≤ n ^ 12 := hz.large.trans (Nat.le_self_pow (by decide) _)
  have hs : F.degree+1 ≤ n^12 := by
    have hp := (j.single hd).degree_le
    change j.degree + 1 + 2 ≤ n at hp
    exact (Nat.add_le_add_right F.degree_le 1).trans
      ((by omega : j.degree+1 ≤ n).trans (Nat.le_self_pow (by decide) _))
  have hr : I.rows+1 ≤ n^12 := by
    have hi := ht.1.le.trans ((count_le q.leaf.frame (q.gamma F)
      q.leaf.simple q.leaf.positive).trans hz.dimension)
    exact Size.up h₂ (Size.add h₂ hi (Nat.one_le_pow _ _ (by omega))) (by decide)
  rw [Permitted,Matching.packet_eval,Available.extent,Monomial.eval,pow_zero,one_mul,pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (j.single_size hd) _) _)
  apply Size.packet _ hl hs hr
  · change ((q.leaf.frame.gens.map (q.top F).rangeRestrict).map _).length ≤ _
    simp only [Input.packet,List.length_map]
    exact hz.gens
  intro i j z hj
  change (I.cell i j).map (GeneratorCoset.project (q.orbitNumbered F he).action) = some z at hj
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hj
  change (b.generators.map (q.orbitNumbered F he).action).length ≤ _
  rw [List.length_map]
  refine (ht.2 i j b hb).trans ?_
  rw [Nat.card_eq_fintype_card]
  exact (Size.mul hz.degree hz.degree).trans (Nat.le_self_pow (by decide) _)

variable {c : Rules} {r : Rates} (H : Matching.Support c r Available.extent j)

include H in
theorem table_limits (hm : q.Permitted F he I) :
    Ordinary.Table.Limits F c r (q.orbitNumbered F he) I := by
  unfold Permitted at hm
  have ht := q.top_size F he
  refine ⟨?_,?_,?_,fun h₀ => (ht.trans h₀.le).trans (Nat.zero_le _)⟩
  · apply le_trans _ H.bits
    rw [Matching.bits,Matching.packet_eval,Monomial.substitute_eval]
    exact Nat.pow_le_pow_left (Monomial.mono_size _ _ hm) _
  · have hs : F.topLog ≤ F.scale := by unfold Ordinary.Frame.scale; omega
    exact (ht.trans hs).trans (Nat.le_mul_of_pos_right _
      (c.ambient.pos (Scales.mk d).P_pos (Nat.succ_pos _)))
  · apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos F.maxLog))
    apply le_trans _ H.degree
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (Ordinary.Frame.log_pos j))
    rw [Monomial.substitute_eval]
    refine Nat.add_le_add (Monomial.mono_size _ _ ?_) (by simp [Monomial.eval])
    rw [Matching.logs,Monomial.eval,pow_one]
    exact (Matching.packet Available.extent).log_substitute _ hm

end GI.Faithful.Ordinary.Elementary.Task
