module

public import GIMachine.Quartic.Affine.Descent.Problem

@[expose] public section

/-!
# A single reserve for all affine packets

The upper quotient and the lower restricted cover both preserve the
original envelope. The quadratic homogeneous bound therefore pays for
all residual generators at every depth.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent.Problem

open GI.Faithful GI.Vector.Affine GI.Tables GI.Quartic GI.Quartic.Inflation

variable {i : ℕ} (z : Problem i)

theorem two : 2 ≤ z.cap :=
  (by decide : 2 ≤ 16).trans (enough i z.h.large)

theorem large : z.N ≤ z.cap := size_le _ _ _

theorem prime_bound : z.p+1 ≤ z.cap := by
  have hc : z.d+2 ≤ z.cap := (degree_le_request z.hd).trans
    ((request_le_work _).trans (parameter_le _ z.h.large))
  have := z.h.characteristic
  omega

theorem degree_bound : z.m ≤ z.cap^6 :=
  z.view.size.symm.le.trans (z.h.degree.trans (Nat.pow_le_pow_left z.large 6))

theorem width_bound : z.M.width ≤ z.cap^6 :=
  z.h.width.trans (Nat.pow_le_pow_left z.large 6)

theorem size_bound : z.m+1 ≤ z.cap^7 :=
  Size.add z.two z.degree_bound (Nat.one_le_pow _ _ (by have := z.two; omega))

theorem input_bound : z.input.length ≤ z.cap^193 := by
  have ht := z.two
  have hp := Size.up ht (Size.one z.prime_bound) (by decide : 1 ≤ 12)
  have hm := Size.up ht z.size_bound (by decide : 7 ≤ 12)
  have hw := Size.up ht (Size.add ht z.width_bound (Nat.one_le_pow _ _ (by omega)))
    (by decide : 7 ≤ 12)
  have hg := z.h.gens.trans (Nat.pow_le_pow_left z.large 12)
  have h := packet_bound z.u z.x (ht.trans (Nat.le_self_pow (by decide) _)) hp hm hw hg
  rw [← pow_mul] at h
  have hn := Size.add ht (Size.one z.large) (Size.one (by omega : 1 ≤ z.cap))
  rw [input,List.length_append,Codec.nat_length]
  exact Size.plus ht hn h

theorem rows_bound (C : z.M.Cut) : (z.rowsOf C).length ≤ z.cap^30 := by
  have ht := z.two
  have hw := z.width_bound
  have hc := GI.RAM.First.Quartic.Inflation.Affine.rows_bound z.M.coords
    (ht.trans (Nat.le_self_pow (by decide : 6 ≠ 0) _))
    (Size.up ht (Size.one ((Nat.le_succ _).trans z.prime_bound)) (by decide : 1 ≤ 6))
    ((le_max_right _ _).trans hw) C.rows (C.short.trans hw)
  rwa [← pow_mul] at hc

theorem perm_bound (g : z.M.G) :
    ((Codec.permutation z.m).put (z.u g)).length ≤ z.cap^14 := by
  rw [show 14 = 7*2 from rfl,pow_mul]
  exact Size.permutation z.size_bound _

theorem reply_bound (a : z.x.Reply) :
    (Solvable.reply z.u a.answer).length ≤ z.cap^29 := by
  have ht := z.two
  cases he : a.answer with
  | none => exact Nat.one_le_pow _ _ (by omega)
  | some b =>
    have hl := a.short b he
    rw [Nat.card_eq_fintype_card,z.view.size] at hl
    have hg := hl.trans (Size.mul z.degree_bound z.degree_bound)
    have hw := Size.list (Codec.permutation z.m) (b.generators.map z.u) ht
      (by rw [List.length_map]; exact hg : (b.generators.map z.u).length ≤ z.cap^12)
      (by decide : 1 ≤ 14) (fun g h => by
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
        exact z.perm_bound y)
    change (true :: ((Codec.permutation z.m).list.put (b.generators.map z.u) ++
      (Codec.permutation z.m).put (z.u b.rep))).length ≤ _
    rw [List.length_cons,List.length_append]
    exact Size.add ht (Size.plus ht hw (z.perm_bound b.rep)) (Nat.one_le_pow _ _ (by omega))

theorem node_bound (D : ∀ d, Procedures d i) (hn : 0 < z.M.dimension) :
    ((D z.d).run z.x z.h hn).nodes ≤ 2*z.cap^6 := by
  have h := ((D z.d).run_within z.x z.h hn).1
  have hc := z.M.dimension_le_width.trans z.width_bound
  omega

end GI.RAM.First.Quartic.Inflation.Affine.Descent.Problem
