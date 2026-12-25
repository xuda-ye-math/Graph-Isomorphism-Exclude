module

public import GIE.Labels.Rows

@[expose] public section

/-!
# Comparing lists without expanding multiplicities

Weights are summed at the actual colored coset. The finite test looks
at every listed key on both sides. Zero totals need no special marker.
-/

noncomputable section

namespace GIE.Labels

open GI

variable {b : ℕ}

def contribution (x : Row b) (f : Map b) (q : Key b) : ℕ := by
  classical
  exact if move x.key f = q then x.weight else 0

def score (X : List (Row b)) (f : Map b) (q : Key b) : ℕ :=
  (X.map fun x => contribution x f q).sum

def Matches (X Y : List (Row b)) (f : Map b) : Prop :=
  ∀ q, score X f q = score Y 1 q

theorem score_move (X : List (Row b)) (f g : Map b) (q : Key b) :
    score X (f * g) q = score X f (move q g⁻¹) := by
  unfold score
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [contribution, move_mul, move_eq_iff (move _ _) q]

theorem score_zero (X : List (Row b)) (f : Map b) (q : Key b)
    (h : ∀ x ∈ X, move x.key f ≠ q) : score X f q = 0 := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    change contribution x f q + score X f q = 0
    rw [ih (fun y hy => h y (List.mem_cons_of_mem x hy)), add_zero]
    exact ite_eq_right (h x List.mem_cons_self)

variable {X Y Z : List (Row b)} {f g : Map b}

theorem Matches.shift (h : Matches X Y f) (g : Map b) (q : Key b) :
    score X (f * g) q = score Y g q := by
  rw [score_move, h]
  simpa only [one_mul] using (score_move Y 1 g q).symm

theorem Matches.refl (X : List (Row b)) : Matches X X 1 := fun _ => rfl

theorem Matches.trans (h : Matches X Y f) (k : Matches Y Z g) :
    Matches X Z (f * g) := fun q => (h.shift g q).trans (k q)

theorem Matches.symm (h : Matches X Y f) : Matches Y X f⁻¹ := by
  intro q
  simpa only [mul_inv_cancel] using (h.shift f⁻¹ q).symm

theorem two_sided_test (X Y : List (Row b)) (f : Map b) :
    Matches X Y f ↔
      (∀ y ∈ Y, score X f y.key = score Y 1 y.key) ∧
      (∀ x ∈ X, score Y f⁻¹ x.key = score X 1 x.key) := by
  refine ⟨fun h => ⟨fun _ _ => h _, fun _ _ => h.symm _⟩, ?_⟩
  rintro ⟨hy, hx⟩ q
  by_cases h : ∃ y ∈ Y, y.key = q
  · obtain ⟨y, hy', rfl⟩ := h
    exact hy y hy'
  by_cases k : ∃ x ∈ X, move x.key f = q
  · obtain ⟨x, hx', rfl⟩ := k
    have h₁ := score_move X 1 f (move x.key f)
    have h₂ := score_move Y 1 f⁻¹ x.key
    rw [one_mul, move_cancel] at h₁
    rw [one_mul, inv_inv] at h₂
    exact h₁.trans ((hx x hx').symm.trans h₂)
  rw [score_zero X f q (fun x hx' he => k ⟨x, hx', he⟩),
      score_zero Y 1 q (fun y hy' he => h ⟨y, hy', (move_one _).symm.trans he⟩)]

def aut (X : List (Row b)) : Subgroup (Map b) where
  carrier := {f | Matches X X f}
  one_mem' := Matches.refl X
  mul_mem' := Matches.trans
  inv_mem' := Matches.symm

theorem transporter (h : Matches X Y f) :
    {g | Matches X Y g} = RightSet (aut X) f := by
  ext g
  change Matches X Y g ↔ Matches X X (g * f⁻¹)
  exact ⟨fun k => k.trans h.symm, fun k => by simpa using k.trans h⟩

theorem matches_ternary (X Y : List (Row b)) : TernaryClosed {f | Matches X Y f} :=
  fun _ _ _ h i j => Matches.trans (Matches.trans h (Matches.symm i)) j

@[simp] theorem empty_matches (f : Map b) : Matches [] [] f := fun _ => rfl

end GIE.Labels
