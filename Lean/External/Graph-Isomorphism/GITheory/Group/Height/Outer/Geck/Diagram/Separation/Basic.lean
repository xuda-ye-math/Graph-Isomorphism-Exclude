module

public import GITheory.Group.Height.Outer.Geck.Positive.Period

@[expose] public section

/-!
# Pairings with folded coroots

Sum the ordinary integral pairings over one coroot orbit. On the
diagonal the sum is two by orthogonality. On distinct orbits of
the same sign each summand lies between minus one and one.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {e : ℕ} [Finite ι]

def fold (D : Diagram b) (i k : ι) : ℤ := ∑ l ∈ orbit D k, P.pairing i l

theorem fold_orbit (D : Diagram b) (i : ι) {j k : ι} (hk : k ∈ orbit D j) :
    fold D i k = fold D i j := by
  rw [fold,fold,(orbit_eq_iff D j k).mpr hk]

theorem fold_period (D : Diagram b) (i j : ι) :
    fold D i j = ∑ m ∈ Finset.range (orbit D j).card, P.pairing i ((D.root ^ m) j) := by
  classical
  have hc : orbit D j = (Finset.range (orbit D j).card).image (fun m => (D.root ^ m) j) := by
    ext x
    rw [Finset.mem_image]
    refine ⟨?_,fun ⟨m,_,hm⟩ => hm ▸ orbit_pow_mem D j m⟩
    intro hx
    obtain ⟨m,hm⟩ := (mem_orbit_iff D j x).mp hx
    exact ⟨_,Finset.mem_range.mpr (Nat.mod_lt m (orbit_card_pos D j)),(orbit_pow_mod D j m).trans hm⟩
  conv_lhs => rw [fold,hc]
  rw [Finset.sum_image]
  intro m hm n hn
  exact (orbit_pow_inj D j (Finset.mem_range.mp hm) (Finset.mem_range.mp hn)).mp

variable [P.IsReduced]

theorem fold_self (h : TwistedType b e) (D : Diagram b) (i : ι) : fold D i i = 2 := by
  rw [fold,Finset.sum_eq_single_of_mem i (mem_orbit D i),P.pairing_same]
  intro j hj hji
  exact (orb D i).pairing_zero h (mem_orbit D i) hj hji.symm

theorem fold_entry_bounds (h : TwistedType b e) (D : Diagram b) {i j k : ι}
    (hne : orb D i ≠ orb D j) (hs : b.IsPos i ↔ b.IsPos j) (hk : k ∈ orbit D j) :
    -1 ≤ P.pairing i k ∧ P.pairing i k ≤ 1 := by
  apply laced_long h.vertex.1 k i
  · exact fun he => hne (he.symm ▸ (orb_eq_iff D j k).mpr hk)
  intro he
  have hh : b.IsPos k ↔ b.IsPos j := by
    obtain ⟨m,rfl⟩ := (mem_orbit_iff D j k).mp hk
    change 0 < b.height _ ↔ 0 < b.height _
    rw [← diagramPower_root,diagram_height]
  have hf := hs.trans hh.symm
  have hx : b.IsPos (P.reflectionPerm k k) ↔ ¬ b.IsPos k := Base.IsPos.neg_iff_not b k
  rw [he,hx] at hf
  exact iff_not_self hf.symm

theorem fold_bounds (h : TwistedType b e) (D : Diagram b) {i j : ι}
    (hne : orb D i ≠ orb D j) (hs : b.IsPos i ↔ b.IsPos j) :
    -((orbit D j).card : ℤ) ≤ fold D i j ∧ fold D i j ≤ (orbit D j).card := by
  have he (k : ι) (hk : k ∈ orbit D j) := fold_entry_bounds h D hne hs hk
  constructor
  · have hd := Finset.sum_le_sum (s := orbit D j) (fun k hk => (he k hk).1)
    simpa [fold] using hd
  have hd := Finset.sum_le_sum (s := orbit D j) (fun k hk => (he k hk).2)
  simpa [fold] using hd

end GI.Geck.Bruhat

end
