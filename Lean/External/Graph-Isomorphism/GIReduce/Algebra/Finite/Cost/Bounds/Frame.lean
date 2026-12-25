module

public import GIReduce.Algebra.Finite.Cost.Search
public import GIReduce.Algebra.Finite.Subspace.Residual

@[expose] public section

/-!
# Space reserved for local data along a recursion path

The coordinate bound also bounds the permutation roster, the number
of original subspace rows and the faithful degree. Reserve one possible
block-kernel generator increase per remaining level. A restriction to
an answer coset starts again with at most the square of the degree.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

open Transport

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]
    {N : Frame.{u,v} p P} {h k : ℕ}

structure Capacity (P : Type w) [Fintype P] where
  b : ℕ
  degree : Fintype.card P ≤ b
  g : ℕ

def growth (b : ℕ) := (b^2+b)*(b+b^2)

structure Fits (c : Capacity P) (N : Frame.{u,v} p P) (h : ℕ) : Prop where
  width : N.width ≤ c.b
  points : N.points.length ≤ c.b
  gens : max N.gens.length (Nat.card P * Nat.card P) + h * growth c.b ≤ c.g

variable {c : Capacity P}

theorem lower_width (C : N.Cut) (hc : C.rows.length ≤ N.width) :
    C.lower.width ≤ N.width := by
  have h := N.coords.cut_lengths C.rows
  exact max_le (h.1.le.trans hc) (h.2.2.1.le.trans (le_max_right _ _))

theorem upper_width (C : N.Cut) : C.upper.width = N.width := by
  have h := N.coords.cut_lengths C.rows
  exact congrArg₂ max h.2.1 h.2.2.2

theorem residual_width (x : Rows N) (C : N.Cut) (he : ∀ g, g ∈ x.endpoints C) :
    (x.space C he).width ≤ N.width^2 := by
  have h := N.coords.endomorphisms.cut_lengths (x.constraints C)
  have hl := N.coords.end_lengths
  refine (max_le ?_ ?_).trans N.pairs_bound
  · exact h.2.1.le.trans (hl.1.trans (Nat.mul_comm _ _)).le
  · exact h.2.2.2.le.trans hl.2.le

namespace Fits

theorem pairCount (e : Fits c N h) : N.pairs ≤ c.b^2 :=
  N.pairs_bound.trans (Nat.pow_le_pow_left e.width 2)

theorem count (e : Fits c N h) : N.gens.length ≤ c.g :=
  (le_max_left _ _).trans ((Nat.le_add_right _ _).trans e.gens)

theorem degree (e : Fits c N h) : Nat.card P * Nat.card P ≤ c.g :=
  (le_max_right _ _).trans ((Nat.le_add_right _ _).trans e.gens)

theorem added (e : Fits c N h) : N.added ≤ growth c.b :=
  Nat.mul_le_mul (Nat.add_le_add e.pairCount e.points) (Nat.add_le_add c.degree e.pairCount)

theorem weaken (e : Fits c N h) (hk : k ≤ h) : Fits c N k where
  width := e.width
  points := e.points
  gens := (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _).trans e.gens

theorem lower (e : Fits c N h) (C : N.Cut) (hc : C.rows.length ≤ N.width) :
    Fits c C.lower h := ⟨(lower_width C hc).trans e.width,e.points,e.gens⟩

theorem upper (e : Fits c N h) (C : N.Cut) :
    Fits c C.upper h := ⟨(upper_width C).le.trans e.width,e.points,e.gens⟩

theorem space (e : Fits c N h) (x : Rows N) (C : N.Cut) (he : ∀ g, g ∈ x.endpoints C)
    (hb : N.width^2 ≤ c.b) : Fits c (x.space C he) h :=
  ⟨(residual_width x C he).trans hb,e.points,e.gens⟩

theorem restrict (e : Fits c N h) (s : List N.G) (hs : s.length ≤ Nat.card P * Nat.card P) :
    Fits c (N.restrict s) h := by
  refine ⟨e.width,e.points,?_⟩
  have hl : (N.restrict s).gens.length = s.length := by simp [Frame.restrict,asMembers]
  rw [hl,max_eq_right hs]
  exact (Nat.add_le_add_right (le_max_right _ _) _).trans e.gens

theorem expand (e : Fits c N (h+1)) (s : List N.G)
    (hs : s.length ≤ N.gens.length + N.added) : Fits c (N.restrict s) h := by
  refine ⟨e.width,e.points,?_⟩
  have hl : (N.restrict s).gens.length = s.length := by simp [Frame.restrict,asMembers]
  have hg := e.gens
  have ha := e.added
  rw [Nat.succ_mul] at hg
  rw [hl]
  omega

end Fits
end GI.FiniteAlgebra.Dispatch.Cost
