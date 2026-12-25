module

public import GIReduce.Bound.Solvable.Split

@[expose] public section

/-!
# The elementary-layer equalizer

Each recursive subproblem starts with compression on the original
pair of permutation domains. The leaf operation receives a proof
that its input is short and lies in the prescribed subgroup. Its
individual fee is propagated through the branches.
-/

namespace GI.Faithful.Layer

open GI.Position GI.Position.Equalizer GI.FiniteAlgebra.Transport

variable {G H S : Type} [Group G] [Group H] [Group S] {q : ℕ}
    {w : S →* Wreath G (Fin q)} {f : G →* H} {rate : ℕ}
    (leaf : AtOne w f rate) (test : List (S × S) → S × S → Bool)
    (ok : MembershipSpec test) [Finite S]

def noPositions (I : Finset (Fin q)) (hi : I.card = 0) : Solve w f rate I :=
  fun a _ _ => ⟨⟨some a,1⟩,by rw [Finset.card_eq_zero.mp hi,empty]; rfl,
    Nat.one_le_pow _ _ (by decide),fun _ => 0,Nat.zero_le _⟩

def onePosition (i : Fin q) : Solve w f rate {i} :=
  fun a ha hp =>
    let h := compact_exact test ok a
    let e : Site w f i (compact test a) := ⟨h.le.trans ha,ready_mono w hp h.le⟩
    let r := leaf i (compact test a) e (compact_short test ok a)
    (r.swapInput h).relax (Nat.one_le_pow _ _ (by decide))

def indices (q : ℕ) : Tables.Subset.Domain (Fin q) :=
  ⟨List.finRange q,List.nodup_finRange q,List.mem_finRange⟩

def nextLevel {n : ℕ} (prev : ∀ I : Finset (Fin q), I.card ≤ n → Solve w f rate I)
    (I : Finset (Fin q)) (hi : I.card ≤ n+1) : Solve w f rate I := by
  if he : I.card = 0 then exact noPositions I he
  else if hs : I.card = 1 then
    rw [Tables.Subset.Domain.single_eq I hs]
    exact onePosition leaf test ok _
  else
    let J := (indices q).first I (I.card/2)
    have hj : J ⊆ I := (indices q).first_subset _ _
    have hk : J.card = I.card/2 := (indices q).first_card _ (by omega)
    have hl := Finset.card_sdiff_of_subset hj
    exact bisect hj (by omega) hk (prev J (by omega)) (prev (I \ J) (by omega))

def compute : ∀ (n : ℕ) (I : Finset (Fin q)), I.card ≤ n → Solve w f rate I
  | 0, I, hi => noPositions I (Nat.eq_zero_of_le_zero hi)
  | n+1, I, hi => fun a ha hp =>
    let h := compact_exact test ok a
    let r := nextLevel leaf test ok (compute n) I hi (compact test a)
      (h.le.trans ha) (ready_mono w hp h.le)
    (r.swapInput h).shorten test ok

variable (a : GeneratorCoset (S × S)) (ha : a.solutions ⊆ matched w f)

def compareAll : Checked w rate (2^(6*q)) Finset.univ a :=
  let h : (Finset.univ : Finset (Fin q)).card = q := by simp
  let r := compute leaf test ok q Finset.univ h.le a ha (root_ready _ _)
  (r.relax (by rw [h])).shorten test ok

theorem compare_short :
    BudgetTest.Short (compareAll leaf test ok a ha).data.answer :=
  reduce_short test ok _

omit [Finite S] in
theorem full_iff (w : S →* Wreath G (Fin q)) (x : S × S) :
    agrees w Finset.univ x ↔ w x.1 = w x.2 := by
  rw [agrees,WreathAction.lock_iff,← mul_inv_eq_one,← map_inv,← map_mul]
  constructor
  · intro h
    exact Wreath.ext (funext fun i => (h i (Finset.mem_univ i)).2)
      (Equiv.Perm.ext fun i => (h i (Finset.mem_univ i)).1)
  · intro h i _
    rw [h]
    exact ⟨rfl,rfl⟩

theorem compare_exact (x : S × S) :
    x ∈ answers (compareAll leaf test ok a ha).data.answer ↔
      x ∈ a.solutions ∧ w x.1 = w x.2 := by
  rw [Checked.exact]
  exact and_congr_right' (full_iff w x)

end GI.Faithful.Layer
