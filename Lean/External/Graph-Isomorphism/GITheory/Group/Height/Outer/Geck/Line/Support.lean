module

public import GITheory.Group.Height.Outer.Geck.Line.Piece
public import GITheory.Group.Height.Outer.Geck.Line.Lift

@[expose] public section

/-!
# Support along one positive integral ray

The only possible nonzero shifts in a root matrix minus the identity
are the root and its second and third multiples. A lifted expansion
gives this statement without division in the target field.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    {k : Type*} [Field k] {s : Specialization K k}
    [Fintype ι] [P.IsReduced] {j : ι}

namespace Frame

variable (C : Frame b K j)

theorem second_degree : Homogeneous ((2:ℕ) • P.root j) (C.generator^2) := by
  rw [two_smul,pow_two]
  exact C.generator_degree.mul C.generator_degree

theorem third_degree : Homogeneous ((3:ℕ) • P.root j) (C.generator^3) := by
  rw [show (3:ℕ) = 2 + 1 from rfl,succ_nsmul,pow_succ]
  exact C.second_degree.mul C.generator_degree

theorem delta [CharZero K] (a : K) :
    matrix (C.element a) - 1 =
      a • C.generator + (a^2/2) • (C.generator^2) + (a^3/6) • (C.generator^3) := by
  rw [expansion]
  abel

theorem support_zero [CharZero K] (a : K) :
    Supported {μ | ∃ n : ℕ, 0 < n ∧ μ = n • P.root j} (C.element a) := by
  intro i l hn
  rw [delta,Matrix.add_apply,Matrix.add_apply] at hn
  by_cases h₁ : (a • C.generator) i l = 0
  · by_cases h₂ : ((a^2/2) • (C.generator^2) : Mat b K) i l = 0
    · rw [h₁,h₂,zero_add,zero_add] at hn
      exact ⟨3,by decide,(C.third_degree.smul _ _ _ hn)⟩
    exact ⟨2,by decide,C.second_degree.smul _ _ _ h₂⟩
  exact ⟨1,by decide,by rw [one_smul]; exact C.generator_degree.smul _ _ _ h₁⟩

theorem support (a : K) :
    Supported {μ | ∃ n : ℕ, 0 < n ∧ μ = n • P.root j} (C.element a) := by
  obtain ⟨L,_,_,⟨t⟩⟩ := Specialization.exists_lift K
  obtain ⟨D,hD⟩ := exists_lift t C
  obtain ⟨r,hr⟩ := t.onto a
  exact fun i l h => D.support_zero r i l (t.ne ((hD.element hr).delta i l) h)

theorem support_of_closed {S : Set M} (hs : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hj : P.root j ∈ S) (a : K) : Supported S (C.element a) := by
  refine (C.support a).mono ?_
  rintro _ ⟨n,hn,rfl⟩
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n; simpa using hj
    rw [succ_nsmul]
    exact hs _ (ih (by omega)) _ hj

theorem other_piece {i : ι} (hi : i ≠ j) (a : K) :
    piece (P.root i) (matrix (C.element a) - 1) = 0 := by
  let _ := Module.isTorsionFree_int_iff_hasUniqueDiv.mp (GI.Geck.torsionFree P)
  ext k l
  rw [piece_apply,Matrix.zero_apply]
  split
  next he =>
    by_contra hn
    obtain ⟨n,hp,hw⟩ := C.support a k l hn
    rw [he] at hw
    by_cases h : n = 1
    · rw [h,one_smul] at hw
      exact hi (P.root.injective hw)
    let _ : n.AtLeastTwo := ⟨by omega⟩
    exact P.nsmul_notMem_range_root ⟨i,hw⟩
  rfl

theorem read_other {i : ι} (D : Frame b K i) (hi : i ≠ j) (a : K) :
    D.read (C.element a) = 0 := D.read_zero (C.other_piece hi a)

end Frame
end GI.Geck.Bruhat
