module

public import GITheory.Group.Height.Proper.Count
public import GITheory.Group.Height.Proper.Drop
public import GITheory.Group.Height.Proper.Potential

@[expose] public section

/-!
# The first-stage proper row estimate

A proper supplement either loses one unit of height or loses at least
half the mass of the entire inner product. The latter inequality is
additive and independent of any bound on automorphism groups. Only its
conversion to a constant fraction uses the row size bound.
-/

namespace GI.Height.Proper.Row

open Function Subgroup

variable {P I T : Type} [Group P] [Finite P] [Group T] [Finite T]
    [Finite I] [IsSimpleGroup T] [Group.IsPerfect T] {A F : Subgroup P} [F.Normal]
    {j : ℕ} {p : I → F →* T} (r : Row p)

include r

theorem mass_power : mass F = Nat.card I * mass T :=
  (mass.congr r.equiv).trans (mass.power T I)

theorem loss (h : A ⊔ F = ⊤) (ha : A ≠ ⊤)
    (hf : ∀ i, Surjective (coord A (p i))) :
    2 * mass A + mass F ≤ 2 * mass P := by
  have he : 2 * mass (F.subgroupOf A) ≤ mass F := by
    rw [r.mass_power]
    exact repeated_mass _ (r.separate_restricted A) (r.repeat_kernel h ha hf)
  rw [mass.quotient (F.subgroupOf A),mass.congr (upperEquiv h),mass.quotient F]
  omega

theorem dichotomy (h : A ⊔ F = ⊤) (ha : A ≠ ⊤) (small : Cheap T)
    (hu : At j (P ⧸ F)) (ht : ∀ i, Paid (j+1) (p i)) :
    height A ≤ j ∨ height A ≤ j+1 ∧ 2 * mass A + mass F ≤ 2 * mass P := by
  by_cases hn : At j A
  · exact Or.inl (height.le_iff.mpr hn)
  have hf := r.full h small hu ht hn
  exact Or.inr ⟨height.le_iff.mpr (r.full_witness h hu ht hf).at_succ,r.loss h ha hf⟩

variable {H : Type} [Group H] [Finite H]

theorem proper (h : A ⊔ F = ⊤) (ha : A ≠ ⊤) (hnt : Nontrivial A) (small : Cheap T)
    (hu : At j (P ⧸ F)) (ht : ∀ i, Paid (j+1) (p i))
    (hsize : mass P ≤ 130 * mass F) (hj : j+1 ≤ height H) (hm : mass P ≤ mass H) :
    potential A ≤ potential H - 1/512 := by
  rcases r.dichotomy h ha small hu ht with hh|⟨hh,hs⟩
  · have hp := potential.unit hnt (show height A < height H by omega)
      ((mass.mono A).trans hm)
    linarith
  exact potential.fraction hnt (hh.trans hj) (by omega)

end GI.Height.Proper.Row
