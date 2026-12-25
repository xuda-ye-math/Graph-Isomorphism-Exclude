module

public import GIReduce.Position.Batches.Actual

@[expose] public section

/-!
# Reading a coset from the saved complement answers

A single search uses only equality of rows and the explicit mixed test.
Its correctness requires coverage of the left cosets, with no dependence
on their ordering or on the choice of any returned generators.
-/

namespace GI.Position.Batches.Context.Corrections

open BudgetTest GI.FiniteAlgebra.Transport WreathAction

universe u v
variable {F V C T : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] [Group T]
  {D : Context F H V C} {M Y : Subgroup H} {U : Submodule F V}
  {G X : Type v} [Group G] [DecidableEq G] [DecidableEq X]
  (E : D.Corrections M U) (w : M →* Wreath G X) (t : ℕ) (xs : List X)
  (s : List (D.batchGroup M U)) (x y : U) (hu : U = D.orbitSpan Y x.val)
  (hc : D.Commutes Y M) (ψ : T →* Y)
  (a : E.ArchiveOver w t xs s x y hu hc ψ) (g : D.batchGroup M U) (r : Row X)

def matchesRow (z : Record X (D.batchGroup M U) T) : Bool :=
  decide (z.1.1 = r) && accepts (D.batchMap U w) r (z.1.2⁻¹*g)

def selectRow : Option (GeneratorCoset T) :=
  (a.data.find? (matchesRow w g r)).bind Prod.snd

theorem selectRow_short : Short (E.selectRow w t xs s x y hu hc ψ a g r) := by
  rw [selectRow]
  cases he : a.data.find? (matchesRow w g r) with
  | none => exact fun _ h => by contradiction
  | some z => exact E.archiveOver_short w t xs s x y hu hc ψ a z (List.mem_of_find?_eq_some he)

variable [Finite M] [Finite X] (hs : listGroup s = ⊤) (hn : xs.length = Nat.card X)
    (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t)

include hs hn hl in
theorem selectRow_iff (hr : r ∈ rows xs t) (v : T) :
    v ∈ answers (E.selectRow w t xs s x y hu hc ψ a g r) ↔
      E.passes x y g (ψ v).val (E.testAlgebra (kernel (D.batchMap U w) r)) := by
  let : Finite (D.batchGroup M U) := batch_finite
  rw [selectRow]
  cases he : a.data.find? (matchesRow w g r) with
  | none =>
    obtain ⟨b,hb,hg⟩ := covers (D.batchMap U w) xs t s hn
      (fun i => (restricted_image w i).trans (hl i)) hs hr g
    obtain ⟨z,hz⟩ := a.get hb
    exact False.elim (List.find?_eq_none.mp he _ hz
      (Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,(accepts_iff _ _ _).mpr hg⟩))
  | some z =>
    obtain ⟨⟨r',b⟩,q⟩ := z
    have hm := List.find?_some he
    simp only [matchesRow,Bool.and_eq_true,decide_eq_true_eq,accepts_iff] at hm
    obtain ⟨rfl,hg⟩ := hm
    obtain ⟨z,hz⟩ := a.valid _ (List.mem_of_find?_eq_some he)
    change z.answer = q at hz
    change v ∈ answers q ↔ _
    rw [← hz,z.sound,Set.mem_preimage,issue_iff]
    exact (E.passes_coset x y (ψ v).val hg).symm

end GI.Position.Batches.Context.Corrections
