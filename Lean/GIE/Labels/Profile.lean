module

public import GIE.Labels.Port

@[expose] public section

/-! # Charging distinct rows in the heaviest batch actually submitted -/

noncomputable section
namespace GIE.Labels

open GI GI.FiniteAlgebra.Transport GIE.Machine
open scoped Classical

variable {b : ℕ}

/-- Equal cosets have one key. The new color is the old color
together with the total binary multiplicity, after duplicates have
been combined. A zero total does not produce a row. -/
def batchKeys (X : List (Row b)) (x : Row b) : Finset (Key b) :=
  ((X.toFinset.filter fun y => y.color = x.color ∧
     listGroup y.generators = listGroup x.generators ∧
     0 < score X 1 y.key ∧ score X 1 y.key = score X 1 x.key).image Row.key)

theorem batch_mem (X : List (Row b)) (x : Row b) (v : Key b) :
    v ∈ batchKeys X x ↔ ∃ y ∈ X, y.key = v ∧ y.color = x.color ∧
      listGroup y.generators = listGroup x.generators ∧
      0 < score X 1 y.key ∧ score X 1 y.key = score X 1 x.key := by
  simp only [batchKeys,Finset.mem_image,Finset.mem_filter,List.mem_toFinset]
  exact ⟨fun ⟨y,⟨h,p⟩,e⟩ => ⟨y,h,e,p⟩,fun ⟨y,h,e,p⟩ => ⟨y,⟨h,p⟩,e⟩⟩

def largest (X : List (Row b)) := X.toFinset.sup fun x => (batchKeys X x).card

def Instance.peak (q : Instance) := max (largest q.left) (largest q.right)

theorem largest_iff (X : List (Row b)) (m : ℕ) :
    largest X ≤ m ↔ ∀ x ∈ X, (batchKeys X x).card ≤ m := by
  simp [largest,Finset.sup_le_iff]

theorem largest_le (X : List (Row b)) : largest X ≤ X.length := by
  rw [largest_iff]
  intro x _
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (List.toFinset_card_le X))

def peak {n : ℕ} (f : Fin n → ℕ) := Finset.univ.sup f

theorem below_peak {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : f i ≤ peak f :=
  Finset.le_sup (f := f) (Finset.mem_univ _)

theorem peak_iff {n m : ℕ} {f : Fin n → ℕ} : peak f ≤ m ↔ ∀ i, f i ≤ m := by
  simp [peak,Finset.sup_le_iff]

/-- The bound can depend on the actual largest batch. Only the lists
are sent to the solver. A constant schedule recovers an ordinary port. -/
structure Schedule (L : Port) where
  rate : ℕ → ℕ → ℕ
  mono : ∀ b, Monotone (rate b)
  run : Routine 0 (fun q => rate q.b q.peak) Instance.input
    (fun q => Candidate.record (L.answer q))

namespace Schedule

variable {L : Port}

def flat (L : Port) : Schedule L where
  rate b _ := L.price b
  mono _ := monotone_const
  run := L.run

def cost (M : Schedule L) (t b m : ℕ) := max t (M.rate b m)

theorem raise (M : Schedule L) (t b : ℕ) {i j : ℕ} (l : i ≤ j) :
    M.cost t b i ≤ M.cost t b j := max_le_max le_rfl (M.mono b l)

end Schedule

end GIE.Labels
