module

public import GIE.Transport.Restriction

@[expose] public section

/-!
# Right actions on the row family

An encoded permutation g moves a point x to g⁻¹ x. Testing a named
monomial after the move therefore pushes the name forward by g.
-/

namespace GIE.Transport

open Finset Matrix Equiv

variable {I J : Type*} {K : Type*} [Field K] {A B : Family I} {d : ℕ}

def move (A : Family I) (g : Perm I) := relabel g⁻¹ A

@[simp] theorem move_card (A : Family I) (g : Perm I) : (move A g).card = A.card :=
  relabel_card _ _

@[simp] theorem move_one (A : Family I) : move A 1 = A := relabel_refl _

theorem move_mul (A : Family I) (g h : Perm I) :
    move A (g*h) = move (move A g) h := by
  rw [move,_root_.mul_inv_rev,Perm.mul_def,relabel_trans]
  rfl

def push (g : Perm I) (s : Finset I) := s.map g.toEmbedding

@[simp] theorem push_one (s : Finset I) : push 1 s = s := map_refl

@[simp] theorem push_card (g : Perm I) (s : Finset I) : (push g s).card = s.card := card_map _

theorem push_mul (g h : Perm I) (s : Finset I) : push (g*h) s = push g (push h s) := by
  rw [push,push,push,Finset.map_map]; rfl

@[simp] theorem push_inv (g : Perm I) (s : Finset I) : push g⁻¹ (push g s) = s := by
  rw [← push_mul,inv_mul_cancel,push_one]

@[simp] theorem push_cancel (g : Perm I) (s : Finset I) : push g (push g⁻¹ s) = s := by
  rw [← push_mul,mul_inv_cancel,push_one]

def shifted (g : Perm I) (f : J → Finset I) (j : J) := push g (f j)

theorem Level.shifted {f : J → Finset I} (h : Level f d) (g : Perm I) :
    Level (Transport.shifted g f) d := by
  constructor
  · intro s hs
    obtain ⟨j,hj⟩ := h.1 (push g⁻¹ s) (by simpa using hs)
    exact ⟨j,by rw [Transport.shifted,hj,push_cancel]⟩
  · intro j
    simpa only [Transport.shifted,push_card] using h.2 j

variable [DecidableEq I]

theorem move_entry (g : Perm I) (s : Finset I) :
    entry K (move A g) s = entry K A (push g s) := by
  have h := entry_relabel K (g⁻¹ : Perm I) A (push g s)
  change entry K (move A g) (push g⁻¹ (push g s)) = _ at h
  rwa [push_inv] at h

theorem Agree.move (h : Agree K A B d) (g : Perm I) :
    Agree K (Transport.move A g) (Transport.move B g) d := by
  intro s hs
  rw [move_entry,move_entry]
  exact h _ (by simpa using hs)

theorem Agree.undo (g : Perm I) :
    Agree K (Transport.move A g) B d ↔ Agree K A (Transport.move B g⁻¹) d := by
  constructor
  · intro h
    simpa only [← move_mul,mul_inv_cancel,move_one] using h.move g⁻¹
  · intro h
    simpa only [← move_mul,inv_mul_cancel,move_one] using h.move g

noncomputable def moveRows (A : Family I) (g : Perm I) : A ≃ move A g :=
  Finset.equivMap (Finset.mapEmbedding (g⁻¹ : Perm I).toEmbedding).toEmbedding A

theorem rows_move (g : Perm I) (f : J → Finset I) :
    (rows K (move A g) f).submatrix (moveRows A g) id = rows K A (shifted g f) := by
  ext x j
  change indicator K (f j) (push g⁻¹ x.val) = indicator K (push g (f j)) x.val
  conv => lhs; arg 2; rw [← push_inv g (f j)]
  simp only [indicator,push,map_subset_map]
  split <;> simp_all

theorem moved_gram (g : Perm I) (f : J → Finset I) :
    (rows K (move A g) f)ᵀ * rows K (move A g) f =
    (rows K A (shifted g f))ᵀ * rows K A (shifted g f) := by
  rw [← rows_move, transpose_submatrix, ← submatrix_mul _ _ _ _ _ (moveRows A g).bijective,
    submatrix_id_id]

theorem moved_fourth (g : Perm I) (f : J → Finset I) :
    fourth (rows K (move A g) f) = fourth (rows K A (shifted g f)) := by
  rw [fourth,fourth,doubled_rows,doubled_rows,moved_gram]
  have e : shifted g (square f) = square (shifted g f) := by
    ext; simp only [shifted,square,push,map_union]
  rw [e]

theorem passes_move {l : List I} {i : ℕ} (hl : ∀ x, x ∈ l)
    (ha : passes K A l i) (g : Perm I) : passes K (move A g) l i := by
  apply (compact_test K _ l i).mp
  have lev := level_names l hl i
  have h := ((compact_test K _ l i).mpr ha).transfer (lev.columns K (lev.shifted g) A)
  obtain ⟨W,hw⟩ := h
  refine ⟨W.submatrix (moveRows A g).symm id,?_⟩
  rw [evaluate,moved_gram]
  have eq := congrArg (fun M => M.submatrix (moveRows A g).symm id) hw
  rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id] at eq
  rw [eq,← rows_move]
  ext x j
  simp

end GIE.Transport
