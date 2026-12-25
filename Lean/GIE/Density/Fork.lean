module

public import GIE.Density.Linkage

@[expose] public section

/-! # Private neighbors of the prospective branch vertices -/

noncomputable section
namespace GIE.Density

open Finset GIE.Flow GIE.Packing
open scoped Classical
variable {V : Type} {G : SimpleGraph V}
variable {A B C S T W U X Y Z : Finset V} {x y z : V} {h k m n d : ℕ}
variable [DecidableEq V]

omit [DecidableEq V] in
theorem assign {I : Type} [Fintype I] (f : I → Finset V)
    (s : ∀ i, Fintype.card I ≤ (f i).card) : ∃ e : I ↪ V, ∀ i, e i ∈ f i := by
  classical
  have u : ∀ T : Finset I, T.card ≤ (T.biUnion f).card := by
    intro T
    rcases T.eq_empty_or_nonempty with rfl|⟨i,l⟩
    · simp
    exact (card_le_univ T).trans ((s i).trans
      (card_le_card fun _ e => mem_biUnion.mpr ⟨i,l,e⟩))
  obtain ⟨g,m,p⟩ := (all_card_le_biUnion_card_iff_existsInjective' f).mp u
  exact ⟨⟨g,m⟩,p⟩

omit [DecidableEq V] in
theorem choose_inside (A : Finset V) (h : k ≤ A.card) :
    ∃ b : Fin k ↪ V, ∀ i, b i ∈ A :=
  assign (fun _ => A) (fun _ => (Fintype.card_fin k).le.trans h)

abbrev Port (r : ℕ) := Fin r × Fin r

structure Fork (G : SimpleGraph V) (U : Finset V) (r : ℕ) where
  branch : Fin r ↪ V
  out : ∀ i, branch i ∉ U
  source : Port r ↪ V
  inside : ∀ i, source i ∈ U
  adjacent : ∀ i, G.Adj (branch i.1) (source i)

omit [DecidableEq V] in
theorem port_card (r : ℕ) : Fintype.card (Port r) = r*r := by
  simp [Port]

theorem Minimal.fork (s : Minimal G k A) (hr : 0 < m) (pow : m*m = k) :
    ∃ U, Nonempty (Fork G U m) ∧ U.Nonempty ∧ Cohesive G U k ∧ 64*k*U.card ≤ size G U := by
  have lm : m ≤ k := pow ▸ Nat.le_mul_of_pos_right m hr
  have b := s.dense.1
  obtain ⟨f,a⟩ := choose_inside A (show m ≤ A.card by omega)
  let S := univ.image f
  have l : S.card = m := (card_image_of_injective _ f.injective).trans
    (card_univ.trans (Fintype.card_fin _))
  have sub : S ⊆ A := image_subset_iff.mpr fun i _ => a i
  let U := A \ S
  have u : U.Nonempty := card_pos.mp (by
    rw [show U = A \ S from rfl,card_sdiff_of_subset sub]
    omega)
  have v (i : V) (p : i ∈ A) : 64*k ≤ deg G U i := by
    have t := s.high i p
    have x : deg G A i ≤ deg G U i + S.card := remaining G
    omega
  obtain ⟨g,w⟩ := assign (fun i : Port m => nbr G U (f i.1)) (by
    intro i
    rw [port_card,pow]
    exact (show k ≤ 64*k by omega).trans (v _ (a i.1)))
  exact ⟨U,⟨⟨f,fun i z => (mem_sdiff.mp z).2 (mem_image_of_mem _ (mem_univ _)),
    g,fun i => (mem_nbr.mp (w i)).1,fun i => (mem_nbr.mp (w i)).2⟩⟩,
    u,s.cohesive.delete sub (by omega),lower fun i p => v _ (mem_sdiff.mp p).1⟩

end GIE.Density
