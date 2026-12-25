module

public import GITheory.Table.Closure
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# Bipartite matching with right coset labels

For each group element, require an incident successful entry at every
vertex on both sides. Under distinct coset labels this is a bijection.
The two-sided formulation keeps the rectangle law valid even when row
and column types differ. It applies equally to tables of entire classes.
-/

namespace GI.Tables.Label

variable {H I J : Type*} [Group H] {M K : Subgroup H} {x y z g : H}

def Same (M : Subgroup H) (x y : H) := x * y⁻¹ ∈ M

theorem same_iff : Same M x y ↔ RightSet M x = RightSet M y :=
  ⟨fun h => (rightSet_eq_of_mem h).symm,
    fun he => ((rightSet_eq_iff _ _ _ _).mp he.symm).2⟩

namespace Same

theorem refl (M : Subgroup H) (x : H) : Same M x x := same_iff.mpr rfl

theorem symm (h : Same M x y) : Same M y x := same_iff.mpr (same_iff.mp h).symm

theorem trans (h : Same M x y) (e : Same M y z) : Same M x z :=
  same_iff.mpr ((same_iff.mp h).trans (same_iff.mp e))

theorem mono (h : Same M x y) (hm : M ≤ K) : Same K x y := hm h

theorem post_iff (g : H) : Same M (x * g) (y * g) ↔ Same M x y := by
  simp only [Same, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

theorem post (h : Same M x y) (g : H) : Same M (x * g) (y * g) := (post_iff g).mpr h

theorem back (h : Same M (x * g) y) : Same M (y * g⁻¹) x := by
  simpa only [mul_inv_cancel_right] using h.symm.post g⁻¹

theorem transport {x' y' : H} (h : Same M (x * g) y) (e : Same M (x' * g) y') :
    Same M x x' ↔ Same M y y' :=
  ⟨fun h' => h.symm.trans ((h'.post g).trans e),
    fun h' => (post_iff g).mp (h.trans (h'.trans e.symm))⟩

end Same

structure Side (H I : Type*) where
  rows : List I
  label : I → H

namespace Side

variable (L : Side H I)

def Distinct (M : Subgroup H) :=
  L.rows.Nodup ∧ ∀ ⦃i j⦄, i ∈ L.rows → j ∈ L.rows → Same M (L.label i) (L.label j) → i = j

def Common (K : Subgroup H) :=
  ∀ ⦃i j⦄, i ∈ L.rows → j ∈ L.rows → Same K (L.label i) (L.label j)

end Side

variable (L : Side H I) (R : Side H J) (T : I → J → Set H)

def Match : Set H :=
  {g | (∀ i ∈ L.rows, ∃ j ∈ R.rows, g ∈ T i j) ∧ (∀ j ∈ R.rows, ∃ i ∈ L.rows, g ∈ T i j)}

def Moves (M : Subgroup H) :=
  ∀ ⦃i j g⦄, i ∈ L.rows → j ∈ R.rows → g ∈ T i j → Same M (L.label i * g) (R.label j)

theorem match_rectangle (h : Rectangle T) :
    Rectangle (fun (X : Side H I) (Y : Side H J) => Match X Y T) := by
  intro X X' Y Y' g a b hg ha hb
  constructor
  · intro i hi
    obtain ⟨j,hj,hij⟩ := hg.1 i hi
    obtain ⟨i',hi',hi'j⟩ := ha.2 j hj
    obtain ⟨j',hj',hi'j'⟩ := hb.1 i' hi'
    exact ⟨_,hj',h hij hi'j hi'j'⟩
  · intro j' hj'
    obtain ⟨i',hi',hi'j'⟩ := hb.2 j' hj'
    obtain ⟨j,hj,hi'j⟩ := ha.1 i' hi'
    obtain ⟨i,hi,hij⟩ := hg.2 j hj
    exact ⟨_,hi,h hij hi'j hi'j'⟩

theorem match_closed (h : Rectangle T) : TernaryClosed (Match L R T) :=
  (match_rectangle T h).entry L R

omit [Group H] in
theorem match_empty (hl : L.rows = []) (hr : R.rows = []) : Match L R T = Set.univ := by
  simp only [Match, hl, hr, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_self,
    Set.ofPred_true]

omit [Group H] in
theorem match_single {i : I} {j : J} (hl : L.rows = [i]) (hr : R.rows = [j]) :
    Match L R T = T i j := by
  ext g
  simp [Match, hl, hr]

end GI.Tables.Label
