module

public import GITheory.Group.Height.Proper.Projection

@[expose] public section

/-!
# Proper simple images force a height drop

If height does not drop, some old coordinate detects the last residual.
Transitivity transports such a detection to every coordinate. The simple
action bound then gives surjectivity on each coordinate. In this full case
the restricted paid tests still form a height witness for the supplement.
-/

namespace GI.Height.Proper.Row

open Function Subgroup

variable {P I T : Type} [Group P] [Finite P] [Group T] [Finite T]
    [IsSimpleGroup T] [Group.IsPerfect T] {A F : Subgroup P} [F.Normal]
    {j : ℕ} {p : I → F →* T} (r : Row p)

include r

theorem full (h : A ⊔ F = ⊤) (small : Cheap T)
    (hu : At j (P ⧸ F)) (ht : ∀ i, Paid (j+1) (p i)) (hn : ¬ At j A) :
    ∀ i, Surjective (coord A (p i)) := by
  have hw : residual j A ≤ F.comap A.subtype := residual.le (upper_at h hu)
  have hx : ∃ x : residual j A, x ≠ 1 := by
    by_contra! hh
    exact hn (residual.bot.mp (bot_unique fun y hy =>
      mem_bot.mpr (congrArg (fun z : residual j A => z.val) (hh ⟨y,hy⟩))))
  obtain ⟨x,hx⟩ := hx
  have hi : ∃ i, p i (restrict A.subtype hw x) ≠ 1 := by
    by_contra! he
    exact hx (Subtype.ext (Subtype.ext
      (congrArg (fun z : F => z.val) (r.separate _ he))))
  obtain ⟨i,hi⟩ := hi
  intro k
  obtain ⟨a,ha⟩ := r.supplement h i k
  have hk : p k (restrict A.subtype hw (MulAut.conjNormal a x)) ≠ 1 := by
    rw [restrict_commute hw]
    exact mt (ha _).mp hi
  intro t
  obtain ⟨w,hw'⟩ := residual_onto h small (p k) (r.onto k) (ht k) hw _ hk t
  exact ⟨⟨w.val,hw w.property⟩,hw'⟩

omit [Finite P] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] in
theorem separate_some (A : Subgroup P) (x : F.subgroupOf A) (hx : x ≠ 1) :
    ∃ i, coord A (p i) x ≠ 1 := by
  by_contra! he
  exact hx (r.separate_restricted A x he)

theorem full_witness (h : A ⊔ F = ⊤)
    (hu : At j (P ⧸ F)) (ht : ∀ i, Paid (j+1) (p i))
    (hf : ∀ i, Surjective (coord A (p i))) : Witness j (F.subgroupOf A) := by
  refine Detected.witness ?_ (upper_at h hu)
  intro x _ hx
  obtain ⟨i,hi⟩ := r.separate_some _ x hx
  exact ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,
    coord A (p i),hf i,paid h (ht i),hi⟩

theorem drop (h : A ⊔ F = ⊤) (small : Cheap T)
    (hu : At j (P ⧸ F)) (ht : ∀ i, Paid (j+1) (p i))
    (i : I) (hi : ¬ Surjective (coord A (p i))) : height A ≤ j := by
  exact height.le_iff.mpr (by_contra fun hn => hi (r.full h small hu ht hn i))

theorem bound (h : A ⊔ F = ⊤) (small : Cheap T)
    (hu : At j (P ⧸ F)) (ht : ∀ i, Paid (j+1) (p i)) : height A ≤ j+1 := by
  by_cases hn : At j A
  · exact (height.le_iff.mpr hn).trans (Nat.le_succ _)
  exact height.le_iff.mpr (r.full_witness h hu ht (r.full h small hu ht hn)).at_succ

end GI.Height.Proper.Row
