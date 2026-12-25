module

public import GIMachine.Quartic.Aligned.Common.Input

@[expose] public section

/-!
# Bit length of every common comparison request

The bound is independent of the correctness of the input packet and
of the answers earlier in the iteration.
-/

namespace GI.RAM.Quartic.Aligned.Common

open GI.Faithful GI.Faithful.Linked.CommonData GI.Tables.Size

theorem fields_bound {N t b : ℕ} (hN : 2 ≤ N) (l : List Bits) (hl : l.length ≤ N^t)
    (hb : ∀ w ∈ l, w.length ≤ N^b) : (fields l).length ≤ N^(t+(b+2)) := by
  have he : (fields l).length ≤ l.length * N^(b+2) := by
    clear hl
    induction l with
    | nil => exact Nat.zero_le _
    | cons w l ih =>
      have hw := hb w List.mem_cons_self
      have hm : 1 ≤ N^(b+1) := Nat.one_le_pow _ _ (by omega)
      have hv : (Driver.frame w).length ≤ N^(b+2) := by
        rw [Driver.frame_length,two_mul]
        exact add hN (add hN hw hw) hm
      rw [fields,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih fun g hg => hb g (List.mem_cons_of_mem w hg)) hv
  exact he.trans (mul hl le_rfl)

variable (J : Job)

theorem base_ge : 2 ≤ J.base := Nat.le_add_left _ _
theorem host_ge : J.width+1 ≤ J.base := Nat.le_succ _
theorem square_le : J.width^2 ≤ J.base^4 :=
  (Nat.pow_le_pow_left (Nat.le_add_right _ _) 2).trans J.base_four.2

theorem residual_bound (i : Fin J.k) :
    ((Codec.permutation J.n).list.put (J.residual i)).length ≤ J.base^7 :=
  list _ _ (base_ge J) ((J.residual_length i).trans (square_le J)) (by decide : 1 ≤ 2)
    (fun _ _ => permutation ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans (host_ge J)) _)

theorem supports_bound : (supports J).length ≤ J.base^10 := by
  have hk : J.k ≤ J.base := J.rows_le.trans
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  apply fields_bound (t := 1) (b := 7) (base_ge J)
  · rw [List.length_ofFn]
    exact one hk
  intro w hw
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  exact residual_bound J i

theorem owners_bound : (owners J).length ≤ J.base^3 := by
  have hn : J.n ≤ J.base := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  apply vector _ _ (base_ge J) hn (le_refl 1)
  intro i
  rw [Codec.nat_length]
  exact one (Nat.le_trans (J.owner i).isLt (J.rows_le.trans hn))

theorem source_bound : ((Codec.permutation J.width).list.put J.source).length ≤ J.base^7 := by
  apply list _ _ (base_ge J) _ (by decide : 1 ≤ 2) (fun _ _ => permutation (host_ge J) _)
  rw [Job.source,List.length_map]
  exact J.host_length.trans J.base_four.2

theorem coset_bound (z : GeneratorCoset J.C.group) (hz : z.generators.length ≤ J.width^2) :
    ((Codec.permutation J.width).list.put (z.project J.view).generators).length ≤ J.base^7 := by
  apply list _ _ (base_ge J) _ (by decide : 1 ≤ 2) (fun _ _ => permutation (host_ge J) _)
  rw [GeneratorCoset.project,List.length_map]
  exact hz.trans (square_le J)

theorem slot_bound (w : Bits) (hw : w ∈ slots J) : w.length ≤ J.base^10 := by
  have h := base_ge J
  have num (x : ℕ) (hx : x ≤ J.width) : (Codec.nat.put x).length ≤ J.base^10 := by
    rw [Codec.nat_length]
    exact up h (one ((Nat.add_le_add_right hx _).trans (host_ge J))) (by decide)
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact num _ (Nat.le_add_right _ _)
  · exact num _ (Nat.le_add_left _ _)
  · exact num _ (J.rows_le.trans (Nat.le_add_left _ _))
  · exact up h (source_bound J) (by decide)
  · exact up h (owners_bound J) (by decide)
  · exact supports_bound J
  · exact up h (permutation (host_ge J) _) (by decide)
  · exact up h (coset_bound J J.U J.first_length) (by decide)
  · exact up h (permutation (host_ge J) _) (by decide)
  exact up h (coset_bound J J.V J.second_length) (by decide)

theorem input_bound : (input J).length ≤ J.base^16 :=
  fields_bound (t := 4) (b := 10) (base_ge J) (slots J)
    ((by decide : 10 ≤ 16).trans J.base_four.1) (slot_bound J)

end GI.RAM.Quartic.Aligned.Common
