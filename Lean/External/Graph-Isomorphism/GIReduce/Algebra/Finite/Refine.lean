module

public import GIReduce.Algebra.Finite.Additive
public import GITheory.Algebra.Finite.Local

@[expose] public section

/-!
# Refining a coset by a sequence of bounded orbit tests

A failed search is conclusive when the local orbit bound holds. Each
successful test returns the full solution coset. The subgroup generators
are compressed on the original faithful permutation domain.
-/

namespace GI.FiniteAlgebra.Transport

variable {G X Y : Type*} [Group G] (ρ : RightAction G Y)

theorem refine_iff (K : Subgroup G) (u v : G) (hv : v ∈ K) (x y : Y)
    (he : ρ.act x (v*u) = y) (g : G) :
    g ∈ RightSet (K ⊓ ρ.stabilizer x) (v*u) ↔ g ∈ RightSet K u ∧ ρ.act x g = y := by
  rw [mem_rightSet, mem_rightSet, Subgroup.mem_inf, RightAction.mem_stabilizer,
    ρ.act_mul x g, ← ρ.act_eq_iff, ← he, eq_comm]
  simp only [mul_inv_rev, ← mul_assoc, K.mul_mem_cancel_right (K.inv_mem hv)]

variable [Fintype X] [DecidableEq X] [DecidableEq G] [DecidableEq Y]
  (σ : RightAction G X) (xs : List X) (B : ℕ)

def refinePoint (a : GeneratorCoset G) (z : Y × Y) : Option (GeneratorCoset G) := do
  let R ← Tables.Bounded.representatives ρ z.1 a.generators B
  let v ← R.find? fun v => decide (ρ.act z.1 (v * a.rep) = z.2)
  let s := Sift.schreierList ρ z.1 a.generators R
  return ⟨compressWith (Sift.fastMember σ xs) s, v * a.rep⟩

variable (hσ : Function.Injective σ.toPerm) (hx : ∀ x, x ∈ xs)
include hσ hx in
theorem refinePoint_correct (a : GeneratorCoset G) (z : Y × Y)
    (hb : Small ρ B (listGroup a.generators) z.1) :
    let t := refinePoint ρ σ xs B a z
    (∀ g, g ∈ answers t ↔ g ∈ answers (some a) ∧ ρ.act z.1 g = z.2) ∧
    (∀ c, t = some c → listGroup c.generators =
      listGroup a.generators ⊓ ρ.stabilizer z.1 ∧ c.generators.length ≤ Nat.card X * Nat.card X) := by
  obtain ⟨R,hR⟩ := hb.representatives
  obtain ⟨_,hr⟩ := Tables.Bounded.representatives_valid hR
  let test := fun v => decide (ρ.act z.1 (v * a.rep) = z.2)
  unfold refinePoint
  rw [hR]
  cases h : R.find? test with
  | none =>
    simp only [test] at h
    simp only [Option.bind_eq_bind, Option.bind_some, h, Option.bind_none]
    refine ⟨fun g => iff_of_false (fun hn => hn) ?_, fun _ h => by contradiction⟩
    rintro ⟨hg,he⟩
    obtain ⟨v,hv,ht⟩ := hr.complete _ (mem_rightSet.mp hg)
    apply List.find?_eq_none.mp h v hv
    rw [decide_eq_true_eq, ρ.act_mul, ht, ← ρ.act_mul, inv_mul_cancel_right, he]
  | some v =>
    have hv := hr.inside _ (List.mem_of_find?_eq_some h)
    have he : ρ.act z.1 (v * a.rep) = z.2 := by
      have h₀ := List.find?_some h
      exact of_decide_eq_true h₀
    have hc := Sift.fastCompress_correct σ hσ xs hx
      (Sift.schreierList ρ z.1 a.generators R)
    have hc' := hc.1.trans (Tables.Bounded.schreier_correct hr)
    simp only [test] at h
    simp only [Option.bind_eq_bind, Option.bind_some, h]
    refine ⟨fun g => ?_, fun c hc₀ => ?_⟩
    · change g ∈ RightSet (listGroup (compressWith (Sift.fastMember σ xs)
        (Sift.schreierList ρ z.1 a.generators R))) (v*a.rep) ↔ _
      rw [hc']
      exact refine_iff _ _ _ _ hv _ _ he _
    · cases hc₀
      exact ⟨hc',hc.2⟩

def sequence (a : GeneratorCoset G) : List (Y × Y) → Option (GeneratorCoset G)
  | [] => some a
  | z :: zs => (refinePoint ρ σ xs B a z).bind fun c => sequence c zs

include hσ hx in
theorem sequence_correct (a : GeneratorCoset G) (ps : List (Y × Y))
    (hb : Local ρ B (listGroup a.generators) ps) (g : G) :
    g ∈ answers (sequence ρ σ xs B a ps) ↔ g ∈ answers (some a) ∧ Hits ρ ps g := by
  induction ps generalizing a with
  | nil => simp [sequence, Hits]
  | cons z ps ih =>
    rw [Local] at hb
    rw [sequence, Hits.cons, ← and_assoc]
    obtain ⟨h,hc⟩ := refinePoint_correct ρ σ xs B hσ hx a z hb.1
    rw [← h]
    cases he : refinePoint ρ σ xs B a z with
    | none => exact iff_of_false (fun hn => hn) (fun h => h.1)
    | some c => exact ih c (by rw [(hc c he).1]; exact hb.2)

include hσ hx in
theorem sequence_length (a : GeneratorCoset G) (ps : List (Y × Y))
    (hb : Local ρ B (listGroup a.generators) ps)
    (c : GeneratorCoset G) (hc : sequence ρ σ xs B a ps = some c) :
    c.generators.length ≤ max a.generators.length (Nat.card X * Nat.card X) := by
  induction ps generalizing a with
  | nil =>
    cases hc
    exact le_max_left _ _
  | cons z ps ih =>
    rw [Local] at hb
    rw [sequence] at hc
    obtain ⟨b,he,hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨heq,hlen⟩ := (refinePoint_correct ρ σ xs B hσ hx a z hb.1).2 b he
    exact (ih b (by rw [heq]; exact hb.2) hc).trans
      ((max_eq_right hlen).le.trans (le_max_right _ _))

end GI.FiniteAlgebra.Transport
