module

public import GIReduce.Vector.Affine.Digit.Choice
public import GIMachine.First.Atom.Prime.Pick

@[expose] public section

/-!
# Choosing the scalar prime by subgroup tests

The order of the scalar image can be large. For a prime ℓ, the
ℓ-th powers generate a proper subgroup modulo the kernel precisely
when ℓ divides the image order. This gives the identical ordered
choice by tests confined to the given permutation cover.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open GI.Vector.Affine.Digit GI.Service

section

variable {G A : Type} [Group G] [Group A] (f : G →* A) [IsCyclic f.range] (s b : List G)

def succeeds (l : ℕ) : Bool := by
  classical
  exact decide (l.Prime ∧ listGroup (generators s b l) ≠ ⊤)

theorem succeeds_iff (l : ℕ) :
    succeeds s b l = true ↔ l.Prime ∧ listGroup (generators s b l) ≠ ⊤ := by
  simp [succeeds]

theorem succeeds_dvd [Finite G] (hs : listGroup s = ⊤) (hb : listGroup b = f.ker) (l : ℕ) :
    succeeds s b l = true ↔ l.Prime ∧ l ∣ Nat.card f.range := by
  rw [succeeds_iff]
  apply and_congr_right
  intro hp
  refine ⟨fun h => ?_, proper f s b hs hb hp⟩
  by_contra hd
  have hc := (hp.coprime_iff_not_dvd.mpr hd).symm
  apply h
  rw [generated f s b hs hb l]
  apply top_unique
  intro g _
  obtain ⟨x,hx⟩ := (powCoprime hc).surjective (f.rangeRestrict g)
  exact ⟨x,Subgroup.mem_top x,hx⟩

variable {P : Type} [Fintype P] [DecidableEq P] {d : ℕ}

theorem choice_eq (D : Domain G P) (hs : listGroup s = ⊤) (hb : listGroup b = f.ker)
    (h : GammaHat d f.range) {Y : Type} (pack : List G → Y) :
    pack (choose D f s b hs hb h).gens =
      (((List.range (d+1)).find? (succeeds s b)).map fun l =>
        pack (generators s b l)).getD (pack s) := by
  have : Finite G := Finite.of_injective _ D.faithful
  let m := D.order s / D.order b
  have hm : m = Nat.card f.range := measure D f s b hs hb
  have he : (List.range (d+1)).find? (succeeds s b) =
      (List.range (d+1)).find? (fun l => decide (l.Prime ∧ l ∣ m)) := by
    apply List.find?_congr
    intro l _
    exact Bool.eq_iff_iff.mpr (by rw [succeeds_dvd f s b hs hb, decide_eq_true_eq, hm])
  rw [he]
  unfold choose
  dsimp only
  split
  next ht =>
    have hn : (List.range (d+1)).find? (fun l => decide (l.Prime ∧ l ∣ m)) = none := by
      apply List.find?_eq_none.mpr
      intro l _ hl
      have e := of_decide_eq_true hl
      exact e.1.ne_one (Nat.eq_one_of_dvd_one (by rw [show (1 : ℕ) = m from ht.symm]; exact e.2))
    rw [hn]
    rfl
  next ht =>
    have hp : ∃ l ∈ List.range (d+1), l.Prime ∧ l ∣ m := by
      obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 from ht)
      exact ⟨l,List.mem_range.mpr (Nat.lt_succ_of_le (prime_le h hl (hm ▸ hd))),hl,hd⟩
    rw [Atom.pick_find _ _ hp]
    rfl

end

end GI.RAM.First.Quartic.Inflation.Affine.Digit
