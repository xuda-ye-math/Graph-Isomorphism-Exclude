module

public import GIE.Scalars.Difference

@[expose] public section

/-! # Moving a normalized cocycle to a lower fixed space -/

noncomputable section
namespace GIE.Scalars

open GI GI.FiniteAlgebra Equiv
variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable {p b : ℕ} [Fact p.Prime]

variable {I E : Type} [Field E]

structure Record (K G I : Type) [Field K] [Group G] where
  a : LinearRight K G (I → K)
  s : Perm I
  σ : MulAut G
  δ : G → I → K
  compat : ∀ g v, turn s (a.act g v) = a.act (σ g) (turn s v)
  cocycle : a.Cocycle δ
  inject : ∀ g, δ g = 0 → g = 1
  moves : ∀ g, δ (σ g) = turn s (δ g)

namespace Record

variable (d : Record K G I)

theorem sub (s : Perm I) (x y : I → K) : turn s (x-y) = turn s x - turn s y := rfl

theorem rotate (i : ℕ) {v : I → K} (h : v ∈ level d.a i) : turn d.s v ∈ level d.a i := by
  induction i generalizing v with
  | zero =>
    have e : v = 0 := (Submodule.mem_bot ..).mp h
    rw [e,show turn d.s (0 : I → K) = 0 from rfl]
    exact Submodule.zero_mem _
  | succ n ih =>
    apply (level_iff d.a).mpr
    intro g
    obtain ⟨k,rfl⟩ := d.σ.surjective g
    rw [← d.compat,← sub]
    exact ih ((level_iff d.a).mp h k)

theorem turns (i n : ℕ) {v : I → K} (h : v ∈ level d.a i) : turn (d.s^n) v ∈ level d.a i := by
  induction n with
  | zero => rw [pow_zero]; exact h
  | succ n ih =>
    rw [pow_succ]
    exact d.rotate i ih

theorem moved (n : ℕ) (x : G) : d.δ ((d.σ^n) x) = turn (d.s^n) (d.δ x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ' d.σ,MulAut.mul_apply,d.moves,ih,pow_succ]
    rfl

def changeBy (j : ℕ) (g : G) := (d.σ^j) g * g⁻¹

theorem difference (j : ℕ) (g : G) :
    d.δ (d.changeBy j g) = d.a.act g⁻¹ (turn (d.s^j) (d.δ g) - d.δ g) := by
  have t := d.cocycle g g⁻¹
  rw [mul_inv_cancel,d.a.cocycle_one d.δ d.cocycle] at t
  rw [changeBy,d.cocycle,d.moved,map_sub,eq_neg_of_add_eq_zero_right t.symm,sub_eq_add_neg]

theorem congr (i j : ℕ) {g : G} {v : I → K}
    (hv : v ∈ level d.a (i+1)) (he : d.δ g - v ∈ level d.a i) :
    d.δ (d.changeBy j g) - (turn (d.s^j) v - v) ∈ level d.a i := by
  let m := turn (d.s^j) v - v
  have hm : m ∈ level d.a (i+1) := Submodule.sub_mem _ (d.turns _ _ hv) hv
  have h := stable_mem d.a ((level d.a i).sub_mem (d.turns i j he) he) g⁻¹
  rw [sub,sub_sub_sub_comm,map_sub] at h
  rw [difference,← sub_add_sub_cancel _ (d.a.act g⁻¹ m) m]
  exact (level d.a i).add_mem h ((level_iff d.a).mp hm _)

end Record

end GIE.Scalars
