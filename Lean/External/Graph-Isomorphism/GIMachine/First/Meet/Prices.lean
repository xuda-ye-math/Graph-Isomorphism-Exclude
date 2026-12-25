module

public import GIMachine.First.Meet.Expressions

@[expose] public section

/-!
# Bounding the two input cosets and the returned coset

A single power controls the input lengths even if the dialogue makes
no call. In a successful branch the reply has degree one greater than
the original degree. Its generator count need not meet the smaller
bound until the final compression.
-/

namespace GI.RAM.First.Meet

open GI.Faithful GI.Tables Formula

variable {G : Type} [Group G] {d p n : ℕ}

def allowance (n : ℕ) := n + 2*(n+3)^5

theorem self_allowance (n : ℕ) : n ≤ allowance n := Nat.le_add_right _ _

theorem tag_length (z : Option (GeneratorCoset (Perm p))) (hz : Compact p z) :
    (tag z).length ≤ (p+2)^5 := by
  have e := Payload.polynomial p
  cases z with
  | none =>
    change 1 ≤ _
    omega
  | some v =>
    change (true :: (Payload.cosetCodec p).put v).length ≤ _
    rw [List.length_cons]
    have := Payload.coset_length v (hz v rfl)
    omega

theorem projected_compact (ρ : G →* Perm p) (z : Answer G) (hz : Compact p z) :
    Compact p (z.map (GeneratorCoset.project ρ)) := by
  intro y h
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [GeneratorCoset.project,List.length_map]
  exact hz u hu

theorem source_size (R : Numbered d p G) {a b : Answer G}
    (ha : Compact p a) (hb : Compact p b) (hp : p ≤ n) :
    (tag (a.map (GeneratorCoset.project R.action)) ++
      tag (b.map (GeneratorCoset.project R.action))).length ≤ allowance n := by
  have l := tag_length _ (projected_compact R.action a ha)
  have r := tag_length _ (projected_compact R.action b hb)
  have e := Nat.pow_le_pow_left (by omega : p+2 ≤ n+3) 5
  rw [List.length_append,allowance]
  omega

theorem result_size (R : Numbered d p G) {z : Option (GeneratorCoset (Source d G))}
    (hz : Compact (1+1*(p+(noExtra d).degree)) z) (hp : p ≤ n) :
    (tag (z.map (GeneratorCoset.project (padded R)))).length ≤ allowance n := by
  have l := tag_length _ (projected_compact (padded R) z hz)
  have e := Nat.pow_le_pow_left
    (show 1+1*(p+(noExtra d).degree)+2 ≤ n+3 by change 1+1*p+2 ≤ n+3; omega) 5
  unfold allowance
  omega

theorem result_count (R : Numbered d p G) {z : Option (GeneratorCoset (Source d G))}
    (hz : Compact (1+1*(p+(noExtra d).degree)) z) (hp : p ≤ n) :
    ∀ y, z.map (GeneratorCoset.project (reduce R)) = some y → y.generators.length ≤ (n+1)^2 := by
  intro y h
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [GeneratorCoset.project,List.length_map]
  exact (hz u hu).trans (Nat.pow_le_pow_left (by change 1+1*p ≤ n+1; omega) 2)

noncomputable def finishPrice (deg n : ℕ) :=
  Window.Compact.coefficient (deg+9) * (Window.Compact.estimate n ((n+1)^2))^120

theorem finishPrice_bound (deg : ℕ) (hp : p ≤ n) :
    Window.Compact.coefficient (deg+9) * (Window.Compact.estimate p ((n+1)^2))^120 ≤
      finishPrice deg n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right hp 1) 6))) 120)

theorem power {f : ℕ → ℕ} (hf : Poly f) (k : ℕ) : Poly (fun n => (f n)^k) := by
  induction k with
  | zero => simpa only [pow_zero] using Poly.const 1
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hf

theorem allowance_poly : Poly allowance :=
  Poly.input.add ((Poly.const 2).mul (power (Poly.input.add (Poly.const 3)) 5))

theorem finishPrice_poly (deg : ℕ) : Poly (finishPrice deg) := by
  have one := Poly.input.add (Poly.const 1)
  have a := (Poly.const 300).mul (power one 6)
  have b := power ((power one 2).add (Poly.const 1)) 2
  exact (Poly.const (Window.Compact.coefficient (deg+9))).mul (power (a.mul b) 120)

end GI.RAM.First.Meet
