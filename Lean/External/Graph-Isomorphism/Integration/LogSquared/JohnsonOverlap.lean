module
public import Integration.LogSquared.JohnsonPairs

/-! # Distinguishing intersecting from disjoint pairs of subsets -/

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section
namespace GI.Verification.Johnson

open GI.Degree GI.Cited Equiv MulAction
variable {α : Type} {q k r : ℕ} {P : Subgroup (Perm α)} {e : α ≃ JohnsonTuple q k r}

private theorem pairs (h : 2 ≤ k) (hk : 2 * k < q) :
    ∃ a b c : JohnsonSet q k,
      a ≠ b ∧ a ≠ c ∧ Disjoint a.val b.val ∧ ¬ Disjoint a.val c.val := by
  obtain ⟨a,_,ha⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin q))) (n := k) (by simp; omega)
  have size : k ≤ (Finset.univ \ a).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin,ha]
    omega
  obtain ⟨b,hb,nb⟩ := Finset.exists_subset_card_eq size
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < a.card by omega)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < b.card by omega)
  have ya := (Finset.mem_sdiff.mp (hb hy)).2
  let c := insert y (a.erase x)
  have nc : c.card = k := by
    unfold c
    rw [Finset.card_insert_of_notMem
      (show y ∉ a.erase x from fun he => ya (Finset.mem_erase.mp he).2),
      Finset.card_erase_of_mem hx]
    omega
  refine ⟨⟨a,ha⟩,⟨b,nb⟩,⟨c,nc⟩,?_,?_,?_,?_⟩
  · exact fun he => ya (show y ∈ a from (show a = b from congrArg Subtype.val he).symm ▸ hy)
  · intro he
    apply ya
    rw [show a = c from congrArg Subtype.val he]
    exact Finset.mem_insert_self _ _
  · exact Finset.disjoint_left.mpr fun _ he hf => (Finset.mem_sdiff.mp (hb hf)).2 he
  · obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (a.erase x).card by
      rw [Finset.card_erase_of_mem hx]; omega)
    exact fun hd => Finset.disjoint_left.mp hd (Finset.mem_erase.mp hz).2
      (Finset.mem_insert_of_mem hz)

public theorem singleton (str : WreathStructure P e)
    (two : IsMultiplyPretransitive P α 2) (hk : 1 ≤ k) (hkq : 2*k < q)
    (hr : 1 ≤ r) : k = 1 := by
  by_contra bad
  obtain ⟨a,b,c,hab,hac,h₁,h₂⟩ := pairs (by omega : 2 ≤ k) hkq
  let i : Fin r := ⟨0,by omega⟩
  let const : JohnsonSet q k → JohnsonTuple q k r := fun z _ => z
  obtain ⟨σ,f,H⟩ := move str two
    (show const a ≠ const b from fun he => hab (congrFun he i))
    (show const a ≠ const c from fun he => hac (congrFun he i))
  have hd : Disjoint (kSetPerm (f i) a).val (kSetPerm (f i) b).val :=
    (Finset.disjoint_map (f i).toEmbedding).mpr h₁
  obtain ⟨l,r⟩ := H i
  change kSetPerm (f i) a = a at l
  change kSetPerm (f i) b = c at r
  rw [l,r] at hd
  exact h₂ hd

end GI.Verification.Johnson
end
