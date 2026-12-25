module

public import GIE.Density.Arithmetic
public import GIE.Density.Deletion

@[expose] public section

/-! # Extracting a highly connected induced subgraph by a minimum-order argument -/

noncomputable section
namespace GIE.Density

open Finset GIE.Flow GIE.Packing
open scoped Classical
variable {V : Type} {G : SimpleGraph V}
variable {A B C S T W U X Y Z : Finset V} {x y z : V} {h k m n d : ℕ}
variable [DecidableEq V]

def Cohesive (G : SimpleGraph V) (A : Finset V) (k : ℕ) :=
  ∀ S ⊆ A, S.Nonempty → ∀ T ⊆ A, T.Nonempty → Separate G S T →
    S.card + T.card + k ≤ A.card

def Dense (G : SimpleGraph V) (k : ℕ) (U : Finset V) :=
  256*k ≤ U.card ∧ 512*k*U.card < size G U + 512*k*(128*k)

structure Minimal (G : SimpleGraph V) (k : ℕ) (U : Finset V) : Prop where
  dense : Dense G k U
  small : ∀ A ⊂ U, ¬Dense G k A

omit [DecidableEq V] in
theorem obtain_minimal (hk : 0 < k) (s : A.Nonempty) (h : 512*k*A.card ≤ size G A) :
    ∃ U, U ⊆ A ∧ Minimal G k U := by
  have m := Nat.lt_of_mul_lt_mul_right (h.trans_lt (size_lt G s))
  have a : Dense G k A := by
    refine ⟨by omega,lt_of_le_of_lt h (Nat.lt_add_of_pos_right ?_)⟩
    exact Nat.mul_pos (Nat.mul_pos (by decide) hk) (Nat.mul_pos (by decide) hk)
  let c := A.powerset.filter (Dense G k)
  have f : A ∈ c := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,a⟩
  obtain ⟨U,b,r⟩ := exists_min_image c Finset.card ⟨_,f⟩
  obtain ⟨p,q⟩ := mem_filter.mp b
  have z := mem_powerset.mp p
  exact ⟨U,z,q,fun B v i => (card_lt_card v).not_ge
    (r B (mem_filter.mpr ⟨mem_powerset.mpr (v.1.trans z),i⟩))⟩

theorem Minimal.high (s : Minimal G k U) (x : V) (a : x ∈ U) :
    256*k < deg G U x := by
  obtain ⟨l,d⟩ := s.dense
  have p := first_floor l d (size_lt G ⟨_,a⟩)
  have v := not_lt.mp (show ¬ (512*k*(U.erase x).card <
      size G (U.erase x) + 512*k*(128*k)) from
    fun e => s.small _ (erase_ssubset a) ⟨by rw [card_erase_of_mem a]; omega,e⟩)
  have b : (U.erase x).card + 1 = U.card := card_erase_add_one a
  have m := congrArg (512*k * ·) b
  simp only [Nat.mul_add,Nat.mul_one] at m
  rw [erase_size G a] at d
  omega

theorem Minimal.side (s : Minimal G k U) (a : S ⊆ U) (u : S.Nonempty)
    (b : T ⊆ U) (v : T.Nonempty) (e : Separate G S T) :
    size G (U \ S) + 512*k*(128*k) ≤ 512*k*(U \ S).card := by
  obtain ⟨x,p⟩ := v
  have w := (s.high x (b p)).trans (e.swap.room b p)
  exact not_lt.mp fun h => s.small _ (sdiff_ssubset a u) ⟨w.le,h⟩

theorem Minimal.cohesive (s : Minimal G k U) : Cohesive G U (128*k) := by
  intro S a u T b v e
  have d := card_le_card (union_subset a b)
  rw [card_union_of_disjoint e.1] at d
  by_contra! z
  apply first_cut (c := U.card-(S.card+T.card)) (by omega) _ (e.cover a) s.dense.2
    (s.side a u b v e) (s.side b v a u e.swap)
  rw [card_sdiff_of_subset a,card_sdiff_of_subset b]
  omega

theorem Cohesive.delete (w : Cohesive G A m) (s : S ⊆ A) (p : S.card + k ≤ m) :
    Cohesive G (A \ S) k := by
  intro T a v U b u e
  have l := w T (a.trans sdiff_subset) v U (b.trans sdiff_subset) u e
  rw [card_sdiff_of_subset s]
  omega

end GIE.Density
