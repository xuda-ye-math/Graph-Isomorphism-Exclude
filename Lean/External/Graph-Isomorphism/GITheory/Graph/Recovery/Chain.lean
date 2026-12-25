module

public import GIModel.FullReply

@[expose] public section

/-!
# Recovering the full automorphism group from prescribed images

Permutation multiplication is function composition. If g and t agree at i,
then t⁻¹ * g fixes i. The prefix length ranges from zero through n.
-/

namespace GI.Recovery

variable {n : ℕ} (G : SimpleGraph (Fin n))

def autGroup : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | ∀ i j, G.Adj i j ↔ G.Adj (g i) (g j)}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := by
    intro g h hg hh i j
    exact (hh i j).trans (hg (h i) (h j))
  inv_mem' := by
    intro g hg i j
    simpa using (hg (g⁻¹ i) (g⁻¹ j)).symm

def Fixes (k : ℕ) (g : Equiv.Perm (Fin n)) : Prop :=
  ∀ x : Fin n, x.val < k → g x = x

def Trial (i y : Fin n) (g : Equiv.Perm (Fin n)) : Prop :=
  g ∈ autGroup G ∧ Fixes i.val g ∧ g i = y

/-- A table need only retain one representative for each realizable image. -/
def ExactTrials (t : Fin n → Fin n → Option (Equiv.Perm (Fin n))) : Prop :=
  ∀ i y, match t i y with
    | none => ¬ ∃ g, Trial G i y g
    | some g => Trial G i y g

variable {G} {t : Fin n → Fin n → Option (Equiv.Perm (Fin n))}

theorem ExactTrials.hit (ht : ExactTrials G t) {i y : Fin n} {g : Equiv.Perm (Fin n)}
    (hg : Trial G i y g) :
    ∃ h, t i y = some h ∧ Trial G i y h := by
  have hx := ht i y
  cases he : t i y with
  | none => rw [he] at hx; exact (hx ⟨g,hg⟩).elim
  | some h => rw [he] at hx; exact ⟨h,rfl,hx⟩

theorem Fixes.image_ge {i : Fin n} {g : Equiv.Perm (Fin n)}
    (hg : Fixes i.val g) : i ≤ g i := by
  by_contra! h
  exact (ne_of_lt h) (g.injective (hg (g i) h))

theorem Trial.residual {i y : Fin n} {g h : Equiv.Perm (Fin n)}
    (hg : Trial G i y g) (hh : Trial G i y h) :
    h⁻¹ * g ∈ autGroup G ∧ Fixes (i.val + 1) (h⁻¹ * g) := by
  refine ⟨(autGroup G).mul_mem ((autGroup G).inv_mem hh.1) hg.1, ?_⟩
  intro x hx
  change h.symm (g x) = x
  apply h.symm_apply_eq.mpr
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with lt | eq
  · exact (hg.2.1 x lt).trans (hh.2.1 x lt).symm
  · rw [Fin.ext eq, hg.2.2, hh.2.2]

theorem ExactTrials.generate (ht : ExactTrials G t)
    (K : Subgroup (Equiv.Perm (Fin n)))
    (hK : ∀ i y g, t i y = some g → g ∈ K) :
    autGroup G ≤ K := by
  suffices step : ∀ k ≤ n, ∀ g ∈ autGroup G, Fixes k g → g ∈ K from
    fun g hg => step 0 (Nat.zero_le _) g hg (fun _ h => (Nat.not_lt_zero _ h).elim)
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self =>
    intro g _ hf
    have : g = 1 := Equiv.ext fun x => hf x x.isLt
    rw [this]
    exact K.one_mem
  | of_succ i hi ih =>
    intro g hg hf
    let j : Fin n := ⟨i,hi⟩
    have tr : Trial G j (g j) g := ⟨hg,hf,rfl⟩
    obtain ⟨h,he,hh⟩ := ht.hit tr
    obtain ⟨hu,hf'⟩ := tr.residual hh
    simpa using K.mul_mem (hK _ _ h he) (ih _ hu hf')

end GI.Recovery
