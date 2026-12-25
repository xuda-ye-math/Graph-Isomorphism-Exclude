module

public import GIReduce.Algebra.Finite.Cost.Permutation.Paired
public import GIReduce.Algebra.Finite.Cost.Permutation.Normal
public import GIReduce.Algebra.Finite.Cost.Preimage.Chain

@[expose] public section

/-!
# A multiplicative preimage including normal closure

Run the scalar dialogue first. On success pass its computed relations
to a normal closure on the source domain. No permutation service is
used when the target misses the image.
-/

namespace GI.FiniteAlgebra.ScalarProgram

open Transport

variable {G H X : Type*} [Group G] [CommGroup H] [DecidableEq H]

theorem Computes.uses {α : Type*} {t : Plan G H α} {x : α} {a : ℕ} (h : Computes t x a) :
    Duplex.Uses service t x a := ⟨h.run,h.bound⟩

abbrev Both (G H X : Type*) :=
  Duplex.Reply (Reply (G := G) (H := H)) (PermutationProgram.Reply (G := G) (X := X))

variable [Fintype X]

def complete (xs : List X) (s : List G) (t : Plan G H (Option (List G × G))) :
    Query (Both G H X) (Option (GeneratorCoset G)) :=
  (Duplex.left t).bind fun z => match z with
  | none => .done none
  | some (l,g) => (Duplex.right (PermutationProgram.normal xs s l)).bind fun k =>
    .done (some ⟨k,g⟩)

def completeUnits (d b a r : ℕ) := r + PermutationProgram.normalUnits d b a (a+1)

variable [DecidableEq G] [DecidableEq X] (π : RightAction G X)
    (hπ : Function.Injective π.toPerm) (xs : List X) (hx : ∀ x, x ∈ xs)
    (s : List G)

def bothService : ∀ q, Both G H X q := Duplex.service service (PermutationProgram.service π)

include hπ hx in
theorem complete_spec {a b n : ℕ} (ha : s.length ≤ a) (hb : xs.length ≤ b)
    (t : Plan G H (Option (List G × G))) (ht : (t.requests service).length ≤ n)
    (hl : ∀ z, t.run service = some z → z.1.length ≤ a+1) :
    Duplex.Uses (bothService π) (complete xs s t) (finish π xs s (t.run service))
      (completeUnits (Fintype.card X) b a n) := by
  unfold bothService complete completeUnits
  have h : Duplex.Uses service t (t.run service) n := ⟨rfl,ht⟩
  refine (h.left _).bind ?_
  cases he : t.run service with
  | none => exact Duplex.Uses.ret _ _ _
  | some z =>
    obtain ⟨l,g⟩ := z
    exact ((PermutationProgram.normal_spec π hπ xs hx hb s l ha
      (hl _ he)).uses.right service).thenRet (fun k => some (⟨k,g⟩ : GeneratorCoset G))

variable [Finite H]
include hπ hx

theorem kernel_spec (χ : G →* H) {b a : ℕ} (hb : xs.length ≤ b) (ha : s.length ≤ a) :
    let d := Fintype.card X
    let ps := s.map fun g => (g,χ g)
    Duplex.Uses (bothService π) (complete xs s (program d ps 1)) (multiplicative π xs ps 1)
      (completeUnits d b a (units d a)) := by
  intro d ps
  have hp : ∀ z ∈ ps, χ z.1 = z.2 := by
    intro z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    rfl
  have h := preimage_spec π ps 1 hπ χ hp
  have hl : ps.length ≤ a := by simpa [ps] using ha
  have he := complete_spec π hπ xs hx s ha hb _ (h.bound.trans (units_mono _ hl))
    (fun z hz => (raw_length d ps 1 (h.run.symm.trans hz)).le.trans (Nat.succ_le_succ hl))
  rw [finish_eq π xs s χ,preimage_exact π xs ps 1 hπ χ hp] at he
  exact he

theorem powered_spec (χ : G →* H) (y : H) {b a m w : ℕ}
    (hb : xs.length ≤ b) (ha : s.length ≤ a) (hm : m < 2^w) :
    let d := Fintype.card X
    let ps := s.map fun g => (g,χ g ^ m)
    Duplex.Uses (bothService π) (complete xs s (prepare χ m d s y)) (multiplicative π xs ps (y^m))
      (completeUnits d b a (prepareUnits d a w)) := by
  intro d ps
  have h := prepare_spec χ m π hπ s y hm
  have ht : prepareUnits d s.length w ≤ prepareUnits d a w :=
    Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.add_le_add le_rfl (units_mono _ ha))
  have hl : ps.length ≤ a := by simpa [ps] using ha
  have he := complete_spec π hπ xs hx s ha hb _ (h.bound.trans ht)
    (fun z hz => (raw_length d ps (y^m) (h.run.symm.trans hz)).le.trans (Nat.succ_le_succ hl))
  rw [finish_eq π xs s (fun g => χ g ^ m),prepare_exact χ m π hπ s y xs hm] at he
  exact he

end GI.FiniteAlgebra.ScalarProgram
