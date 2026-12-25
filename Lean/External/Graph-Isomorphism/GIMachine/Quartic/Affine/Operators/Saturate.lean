module

public import GIMachine.Quartic.Affine.Operators.Extend

@[expose] public section

/-!
# Bounded RAM iteration for the operator span

Start from one identity row. In every round, form the left multiples
in the generator order and reduce. After the first round there are at
most as many rows as tests. A single extra row covers the initial state
even when the test family is empty.
-/

namespace GI.RAM.Quartic.Operators

open Formula GI.FiniteAlgebra Elimination

theorem saturate_bound {p : ℕ} [Fact p.Prime] {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] (cs : List (V →ₗ[ZMod p] ZMod p))
    (op : List (Module.End (ZMod p) V)) (x : V) (n : ℕ) :
    (rows cs (saturate cs op [x] n)).length ≤ capacity p (cs.length + 1) cs.length := by
  have h : (saturate cs op [x] n).length ≤ cs.length + 1 := by
    cases n with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ j => exact Nat.le_succ_of_le (saturate_length _ _ _ _)
  exact (rows_length _ _).trans (Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h))

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G V : α → Type} [∀ i, Group (G i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    (ρ : ∀ i, LinearRight (ZMod (p i)) (G i) (V i))
    (a : ∀ i, Coordinates (ZMod (p i)) (V i))
    (xs : ∀ i, List (ρ i).operators) (hp : Num Γ p)
    (ha : Num Γ (fun i => (a i).tests.length))
    (hb : Word Γ (fun i => rows (a i).tests (a i).gens))
    (hx : Word Γ (fun i => rows ((ρ i).opTests (a i)) (xs i)))

set_option maxHeartbeats 480000 in
include hp ha hb hx in
theorem saturate_word :
    Word Γ (fun i => rows ((ρ i).opTests (a i))
      (saturate ((ρ i).opTests (a i)) ((xs i).map (LinearMap.mulLeft (ZMod (p i))))
        [1] ((ρ i).opTests (a i)).length)) := by
  let cs := fun i => (ρ i).opTests (a i)
  let n := fun i => (cs i).length
  let ops := fun i => (xs i).map (LinearMap.mulLeft (ZMod (p i)))
  let l := fun i => saturate (cs i) (ops i) [1]
  let v := fun i j => rows (cs i) (l i j)
  let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
  have hw := Operators.width ρ a ha hb
  have first : Word Γ (fun i => v i 0) := singleton (identity ρ a ha hb)
  have next : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    have hp' : Num Δ (fun z => p z.1) := (hp.liftFin n).pull id some (fun _ _ => rfl)
    have ha' : Num Δ (fun z => (a z.1).tests.length) := (ha.liftFin n).pull id some (fun _ _ => rfl)
    have hb' : Word Δ (fun z => rows (a z.1).tests (a z.1).gens) :=
      (hb.liftFin n).pull id some (fun _ _ => rfl)
    have hx' : Word Δ (fun z => rows (cs z.1) (xs z.1)) :=
      (hx.liftFin n).pull id some (fun _ _ => rfl)
    let ys := fun z : Σ i, Fin (n i) => l z.1 z.2.val
    have he := extend (Γ := Δ) (p := fun z => p z.1)
      (G := fun z => G z.1) (V := fun z => V z.1) (fun z => ρ z.1) (fun z => a z.1)
      (fun z => xs z.1) ys hp' ha' hb' hx' (Word.input Δ none)
    have out := Elimination.echelon (Γ := Δ) (p := fun z => p z.1) (V := fun z => (ρ z.1).operators)
      (fun z => cs z.1) (fun z => extendRows (ops z.1) (ys z))
      hp' ((hw.liftFin n).pull id some (fun _ _ => rfl)) he
    apply out.congr
    intro z
    dsimp only [v,ys,l]
    rw [saturate]
  exact Word.iterateFin (v := v) first hw next
    (capacity_num hp (hw.add (Num.const _ 1)) hw) (fun _ _ _ => saturate_bound ..)

end GI.RAM.Quartic.Operators
