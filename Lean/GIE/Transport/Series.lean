module

public import GIE.Transport.Pair
public import GIE.Backend.Space

@[expose] public section

/-!
# Solving a subset query by a linear series

Each nonempty intermediate coset is represented on the original v
points. The vector calls are on the original group and its subgroups,
including when their actions on the u positions have kernels.
-/

noncomputable section

namespace GIE.Transport

open GI Equiv

variable {u v t p : ℕ} [Fact p.Prime] {G : Type} [Group G] [DecidableEq G]
  {I : Type} [DecidableEq I] {K : Type} [Field K]

omit [DecidableEq G] in
theorem round_of_solution (ρ : G →* Equiv.Perm I) {A B : Family I} {l : List I} {i : ℕ}
    (hl : ∀ x, x ∈ l) (a : passes K A l i) (b : passes K B l i)
    {z : GeneratorCoset G} (hz : z.solutions = survive K ρ A B i) :
    Round K A B l i (ρ.comp (listGroup z.generators).subtype) (ρ z.rep) := by
  have old : Agree K (move A (ρ z.rep)) B (2*2^i) := by
    change z.rep ∈ survive K ρ A B i
    rw [← hz]
    exact mem_rightSet_self _ _
  refine ⟨hl,a,b,fun g => ?_,old⟩
  have hg : Agree K (move A (ρ (g.val * z.rep))) B (2*2^i) := Fiber.in_old hz g
  rw [map_mul,move_mul,Agree.undo] at hg
  have h := (Agree.undo _).mp old
  exact fun s hs => (hg _ hs).trans (h s hs).symm

def pairIndex (u : ℕ) : Pairs (Fin u) ≃ Fin ((u+1)*(u+1)) :=
  ((finSuccEquiv u).symm.prodCongr (finSuccEquiv u).symm).trans finProdFinEquiv

def fourIndex (n : ℕ) :
    ((Fin n × Fin n) × (Fin n × Fin n)) ≃ Fin ((n*n)*(n*n)) :=
  (finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv

structure Sieve (v : ℕ) (A B : Family (Fin u)) (p : ℕ) [Fact p.Prime] : Prop where
  large : v < p
  safe : ∀ i < u, passes (ZMod p) A (List.finRange u) i ∧
    passes (ZMod p) B (List.finRange u) i

theorem chooseSieve (v : ℕ) (A B : Family (Fin u)) :
    ∃ p ≤ primeCap v (max A.card B.card) (2*(u+1)), ∃ _ : Fact p.Prime, Sieve v A B p := by
  obtain ⟨p,le,pr,hv,h⟩ := safe_levels v A B (List.finRange u) u
  exact ⟨p,le,pr,hv,fun i hi => h i hi.le⟩

variable (S : CoprimeSolver) (D : Acting G v t) (ρ : G →* Equiv.Perm (Fin u))
  (A B : Family (Fin u)) (ok : Sieve v A B p)

def base (h : v < p) : Fiber (survive (ZMod p) ρ A B 0) (v*v) :=
  (S.solve D (D.coprime Fact.out h) (Space.functions (pairIndex u))
    (pairAction (ZMod p) ρ) (pairVector (ZMod p) A) (pairVector (ZMod p) B)).ofEq
    (Set.ext fun g => pair_exact _ _ _ _ g)

def higher (i : ℕ) (hi : i < u) (z : GeneratorCoset G)
    (hz : z.solutions = survive (ZMod p) ρ A B i) :
    Fiber {g : listGroup z.generators | g.val * z.rep ∈ survive (ZMod p) ρ A B (i+1)} (v*v) :=
  let l := List.finRange u
  let H := round_of_solution ρ List.mem_finRange (ok.safe i hi).1 (ok.safe i hi).2 hz
  let C := D.restrict z.generators
  let n := (compact (ZMod p) A l i).length
  (S.solve C (C.coprime Fact.out ok.large) (Space.matrices (fourIndex n)) H.linear
    (Round.vector (ZMod p) A l i) (Round.goal (ZMod p) A B l i (ρ z.rep))).ofEq
    (Set.ext fun g => by
      change _ ↔ Agree _ (move A (ρ (g.val * z.rep))) _ _
      rw [map_mul]
      exact H.exact g)

def series : ∀ i, i ≤ u → Fiber (survive (ZMod p) ρ A B i) (v*v)
  | 0, _ => base S D ρ A B ok.large
  | i+1, hi => (series i (Nat.le_of_succ_le hi)).refine (survive_decrease _ _ _ _ i)
      (higher S D ρ A B ok i hi)

def transport : Fiber {g | move A (ρ g) = B} (v*v) :=
  (series S D ρ A B ok u le_rfl).ofEq
    (survive_result _ _ _ _ (by
      have := Nat.lt_two_pow_self (n := u)
      rw [Fintype.card_fin]
      omega))

include S D ok in
theorem transport_exact :
    let r := (transport S D ρ A B ok).answer
    GI.FiniteAlgebra.Transport.answers r = {g | move A (ρ g) = B} ∧
      ∀ z, r = some z → z.generators.length ≤ v*v :=
  ⟨(transport S D ρ A B ok).exact,(transport S D ρ A B ok).short⟩

end GIE.Transport
