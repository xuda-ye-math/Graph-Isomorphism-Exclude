module

public import GIReduce.Position.Batches.Enumeration
public import GIReduce.Position.Batches.Branches

@[expose] public section

/-!
# Dispatching a batch pair to the kernel of the cut observations

The table may number just one orbit. The cut map need only be defined
on the stabilizer of its source row. Its kernel is normal there, and
every coset found by the bounded scan satisfies the branch factorization
used by the independent product solver.
-/

namespace GI.Position.Batches.Family

open GI.FiniteAlgebra.Transport

universe v

variable {F H V C L T Z P Q : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] [Group L] [Group T]
  {G X : Type v} [Group G] [DecidableEq X] {w : H →* Wreath G X}
  {D : Context F H V C} {t : ℕ} (A : Family D w t)
  (x y : V) (E : A.Choices x) (η : L →* H) [Fintype P] [DecidableEq P]
  (s : List L) (ρ : RightAction L P) (i j : P) (rows : P → Finset X)
  (ψ : T →* A.Y (rows i)) [Group Z] [DecidableEq Z]
  (χ : ρ.stabilizer i →* Z)

def cutBranches : List (GeneratorCoset L) :=
  branchCosets s ρ i j χ.ker (fun l => decide (χ l = 1)) (fun _ => by rw [decide_eq_true_eq,MonoidHom.mem_ker])
    (48 ^ (rows i).card)

variable [Finite L] [Finite Z] (hs : listGroup s = ⊤)
  (hi : Nat.card Z ≤ 48 ^ (rows i).card)
  (hinj : Function.Injective rows)
  (he : ∀ i l, rows (ρ.act i l) = (subsets w).act (rows i) (η l))
  (hp : ∀ l ∈ χ.ker, ∃ v : T, ∃ m : withinBatch w (rows i),
    (ψ v).val * m.val = η l.val)

omit [Finite L] [DecidableEq X] [DecidableEq Z] [DecidableEq P] [Fintype P] in
include hi in
theorem cut_index : χ.ker.index ≤ 48 ^ (rows i).card := by
  rw [Subgroup.index_ker]
  exact (Subgroup.card_le_card_group _).trans hi

omit [DecidableEq X] in
include hi hs in
theorem cut_count : (cutBranches s ρ i j rows χ).length ≤ 48 ^ (rows i).card :=
  branchCosets_count _ _ _ _ _ _ _ _ hs (cut_index ρ i rows χ hi)

omit [DecidableEq X] in
include hi hs he hp in
theorem cut_split (q : GeneratorCoset L) (hq : q ∈ cutBranches s ρ i j rows χ) :
    A.Split η ψ q (rows j) := by
  obtain ⟨hmove,hker,_⟩ := branchCosets_spec _ _ _ _ _ _ _ _ hs
    (cut_index ρ i rows χ hi) q hq
  have h (l : L) (hl : l ∈ q.solutions) : ∃ k ∈ χ.ker, k.val*q.rep = l := by
    change l*q.rep⁻¹ ∈ listGroup q.generators at hl
    rw [hker] at hl
    obtain ⟨k,hk,e⟩ := hl
    exact ⟨k,hk,eq_mul_inv_iff_mul_eq.mp e⟩
  constructor
  · intro l hl
    obtain ⟨k,_,rfl⟩ := h l hl
    rw [← he,ρ.act_mul,show ρ.act i k.val = i from k.property,hmove]
  · intro l hl
    obtain ⟨k,hk,rfl⟩ := h l hl
    obtain ⟨v,m,hvm⟩ := hp k hk
    exact ⟨v,m,by rw [hvm,map_mul]⟩

variable {Reply : Q → Type*}
  (solve : GeneratorCoset L → Query Reply (Option (GeneratorCoset L)))
  (service : ∀ q, Reply q)

include hs hi he hp hinj in
theorem dispatched (hsolve : ∀ q, A.Split η ψ q (rows j) →
    answers ((solve q).run service) = q.solutions ∩ A.cell x y E η (rows i) (rows j)) :
    answers ((assemble (cutBranches s ρ i j rows χ) solve).run service) =
      A.cell x y E η (rows i) (rows j) := by
  refine A.assemble_cell _ solve service x y E η _ _ ?_
    (fun q hq => hsolve q (A.cut_split η s ρ i j rows ψ χ hs hi he hp q hq))
  intro l hl
  exact branchCosets_cover _ _ _ _ _ _ _ _ hs (cut_index ρ i rows χ hi) l
    (hinj ((he i l).trans hl))

omit [DecidableEq X] in
include hs hi he hp in
theorem dispatched_count (m : ℕ) (hsolve : ∀ q, A.Split η ψ q (rows j) →
    ((solve q).requests service).length ≤ m) :
    ((assemble (cutBranches s ρ i j rows χ) solve).requests service).length ≤
      48 ^ (rows i).card * m :=
  (assemble_count _ solve service m
    (fun q hq => hsolve q (A.cut_split η s ρ i j rows ψ χ hs hi he hp q hq))).trans
      (Nat.mul_le_mul_right _ (cut_count s ρ i j rows χ hs hi))

end GI.Position.Batches.Family
