module

public import GIMachine.Quartic.Affine.Descent.Bounds
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# A single reserve for all affine packets
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent.Problem

open GI.Faithful GI.Vector.Affine GI.Tables GI.SingleExponential GI.SingleExponential.Inflation

variable {i : ℕ} (z : Problem i)

theorem singleExponentialTwo : 2 ≤ z.singleExponentialCap :=
  (by decide : 2 ≤ 16).trans (enough i z.h.large)

theorem singleExponentialLarge : z.N ≤ z.singleExponentialCap := size_le _ _ _

theorem prime_bound_singleExponential : z.p+1 ≤ z.singleExponentialCap := by
  have hc : z.d+2 ≤ z.singleExponentialCap := (degree_le_work z.hd).trans
    (parameter_le _ z.h.large)
  have := z.h.characteristic
  omega

theorem degree_bound_singleExponential : z.m ≤ z.singleExponentialCap^6 :=
  z.view.size.symm.le.trans (z.h.degree.trans (Nat.pow_le_pow_left z.singleExponentialLarge 6))

theorem width_bound_singleExponential : z.M.width ≤ z.singleExponentialCap^6 :=
  z.h.width.trans (Nat.pow_le_pow_left z.singleExponentialLarge 6)

theorem size_bound_singleExponential : z.m+1 ≤ z.singleExponentialCap^7 :=
  Size.add z.singleExponentialTwo z.degree_bound_singleExponential (Nat.one_le_pow _ _ (by have := z.singleExponentialTwo; omega))

theorem input_bound_singleExponential : z.input.length ≤ z.singleExponentialCap^193 := by
  have ht := z.singleExponentialTwo
  have hp := Size.up ht (Size.one z.prime_bound_singleExponential) (by decide : 1 ≤ 12)
  have hm := Size.up ht z.size_bound_singleExponential (by decide : 7 ≤ 12)
  have hw := Size.up ht (Size.add ht z.width_bound_singleExponential (Nat.one_le_pow _ _ (by omega)))
    (by decide : 7 ≤ 12)
  have hg := z.h.gens.trans (Nat.pow_le_pow_left z.singleExponentialLarge 12)
  have h := packet_bound z.u z.x (ht.trans (Nat.le_self_pow (by decide) _)) hp hm hw hg
  rw [← pow_mul] at h
  have hn := Size.add ht (Size.one z.singleExponentialLarge) (Size.one (by omega : 1 ≤ z.singleExponentialCap))
  rw [input,List.length_append,Codec.nat_length]
  exact Size.plus ht hn h

theorem rows_bound_singleExponential (C : z.M.Cut) : (z.rowsOf C).length ≤ z.singleExponentialCap^30 := by
  have ht := z.singleExponentialTwo
  have hw := z.width_bound_singleExponential
  have hc := GI.RAM.First.Quartic.Inflation.Affine.rows_bound z.M.coords
    (ht.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _))
    (Size.up ht (Size.one ((Nat.le_succ _).trans z.prime_bound_singleExponential)) (by decide : 1 ≤ 6))
    ((le_max_right _ _).trans hw) C.rows (C.short.trans hw)
  rwa [← pow_mul] at hc

theorem perm_bound_singleExponential (g : z.M.G) :
    ((Codec.permutation z.m).put (z.u g)).length ≤ z.singleExponentialCap^14 := by
  rw [show 14 = 7*2 from rfl,pow_mul]
  exact Size.permutation z.size_bound_singleExponential _

theorem reply_bound_singleExponential (a : z.x.Reply) :
    (Solvable.reply z.u a.answer).length ≤ z.singleExponentialCap^29 := by
  have ht := z.singleExponentialTwo
  cases he : a.answer with
  | none => exact Nat.one_le_pow _ _ (by omega)
  | some b =>
    have hl := a.short b he
    rw [Nat.card_eq_fintype_card,z.view.size] at hl
    have hg := hl.trans (Size.mul z.degree_bound_singleExponential z.degree_bound_singleExponential)
    have hw := Size.list (Codec.permutation z.m) (b.generators.map z.u) ht
      (by rw [List.length_map]; exact hg : (b.generators.map z.u).length ≤ z.singleExponentialCap^12)
      (by decide : 1 ≤ 14) (fun g h => by
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
        exact z.perm_bound_singleExponential y)
    change (true :: ((Codec.permutation z.m).list.put (b.generators.map z.u) ++
      (Codec.permutation z.m).put (z.u b.rep))).length ≤ _
    rw [List.length_cons,List.length_append]
    exact Size.add ht (Size.plus ht hw (z.perm_bound_singleExponential b.rep)) (Nat.one_le_pow _ _ (by omega))

theorem node_bound_singleExponential (D : ∀ d, Procedures d i) (hn : 0 < z.M.dimension) :
    ((D z.d).run z.x z.h hn).nodes ≤ 2*z.singleExponentialCap^6 := by
  have h := ((D z.d).run_within z.x z.h hn).1
  have hc := z.M.dimension_le_width.trans z.width_bound_singleExponential
  omega

end GI.RAM.First.Quartic.Inflation.Affine.Descent.Problem
