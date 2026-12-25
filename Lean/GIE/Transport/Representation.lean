module

public import GIE.Transport.Action

@[expose] public section

/-!
# Representation on the retained columns

The equation C D(g) = C_g determines D(g) uniquely. A column relation
of degree s on A holds after the move g whenever g fixes the moments
through degree 2s. This gives the product law on precisely the subgroup
that survives the preceding comparison.
-/

noncomputable section

namespace GIE.Transport

open Matrix Equiv

variable {K n k m : Type*} [Field K] [Fintype n] [Fintype k] [Fintype m]

theorem GramSafe.relation {A X : Matrix m n K} (hx : GramSafe X)
    (e : Xᵀ * X = Aᵀ * A) (P Q : Matrix n k K) (D : Matrix k k K)
    (eq : A * P * D = A * Q) : X * P * D = X * Q := by
  obtain ⟨W,hw⟩ := hx
  rw [← hw,e]
  simpa only [Matrix.mul_assoc] using congrArg (fun Z => W * Aᵀ * Z) eq

variable {I J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Family I} {d : ℕ} {f : J → Finset I}

omit [Fintype J] [DecidableEq J] in
theorem Level.select [DecidableEq n] {u : n → Finset I} (h : Level u d)
    (hf : ∀ j, (f j).card ≤ d) :
    ∃ P : Matrix n J K, ∀ (A : Family I) (g : Perm I),
      rows K A (Transport.shifted g u) * P = rows K A (Transport.shifted g f) := by
  choose e he using fun j => h.1 _ (hf j)
  refine ⟨(1 : Matrix n n K).submatrix id e,fun A g => ?_⟩
  rw [select_columns]
  ext x j
  change indicator K (push g (u (e j))) x.val = _
  rw [he]; rfl

structure Chart (K : Type*) [Field K] (A : Family I) (f : J → Finset I) (d : ℕ) : Prop where
  small : ∀ j, (f j).card ≤ d
  spans : ∀ s : Finset I, s.card ≤ d → ∃ c, (rows K A f).mulVec c = values K A s
  invertible : IsUnit ((rows K A f)ᵀ * rows K A f)

theorem chart {l : List I} {i : ℕ} (hl : ∀ x, x ∈ l) (h : passes K A l i) :
    Chart K A (compact K A l i).get (2^i) := by
  have lev := level_names l hl i
  refine ⟨?_,?_,h⟩
  · intro j
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (compact_subset K A l i (List.get_mem _ j))
    rw [← hk]
    exact lev.2 k
  · intro s hs
    obtain ⟨k,rfl⟩ := lev.1 s hs
    obtain ⟨D,hD⟩ := (compact_spans K A l i).1
    exact ⟨D.col k, funext fun x => congrArg (fun M => M x k) hD⟩

def action (K : Type*) [Field K] (A : Family I) (f : J → Finset I) (g : Perm I) :=
  let C := rows K A f
  (Cᵀ * C)⁻¹ * (Cᵀ * rows K A (shifted g f))

namespace Chart

theorem unique (h : Chart K A f d) (g : Perm I) {D : Matrix J J K}
    (e : rows K A f * D = rows K A (shifted g f)) : action K A f g = D := by
  unfold action
  dsimp only
  rw [← e,← Matrix.mul_assoc _ _ D]
  exact nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp h.invertible)

theorem correct (h : Chart K A f d) (g : Perm I) :
    rows K A f * action K A f g = rows K A (shifted g f) := by
  choose c hc using fun j => h.spans (push g (f j)) (by simpa using h.small j)
  let D := Matrix.of fun i j => c j i
  have e : rows K A f * D = rows K A (shifted g f) := by
    ext x j
    exact congrFun (hc j) x
  rw [h.unique g e,e]

theorem one (h : Chart K A f d) : action K A f 1 = 1 := by
  apply h.unique
  rw [Matrix.mul_one]
  congr 1; funext j; exact (push_one _).symm

theorem mul [DecidableEq n] {u : n → Finset I} (h : Chart K A f d)
    (lev : Level u d) (safe : GramSafe (rows K A u)) (g t : Perm I)
    (hg : Agree K (move A g) A (2*d)) :
    action K A f (g*t) = action K A f g * action K A f t := by
  apply h.unique
  rw [← Matrix.mul_assoc,h.correct]
  have e := (previous lev _ _).mpr hg
  rw [moved_gram] at e
  have hs := safe.transfer (lev.columns K (lev.shifted g) A)
  obtain ⟨P,hP⟩ := lev.select (K := K) h.small
  obtain ⟨Q,hQ⟩ := lev.select (K := K) (f := shifted t f) (fun j => by
    simpa only [shifted,push_card] using h.small j)
  have tr (a : n → Finset I) : shifted 1 a = a := by ext; simp [shifted]
  have h0 : shifted 1 f = f := by ext; simp [shifted]
  have h1 : shifted 1 (shifted t f) = shifted t f := by ext; simp [shifted]
  have p := hP A 1
  have q := hQ A 1
  rw [tr,h0] at p
  rw [tr,h1] at q
  have r := hs.relation e P Q (action K A f t) (by rw [p,q,h.correct])
  rw [hP,hQ] at r
  have he : shifted (g*t) f = shifted g (shifted t f) := funext fun _ => push_mul _ _ _
  rwa [he]

end Chart

end GIE.Transport
