module

public import GIReduce.Position.Budget.Entry
public import GIReduce.Position.Batches.Actual

@[expose] public section

/-!
# Entries for the actual complement group

The ambient complement is used for the cyclic span and its operators.
The recursive answers and the table live on a supplied group T whose
image in that complement may be proper. Its map need not be injective.
-/

namespace GI.Position.Batches.Context.Corrections

open BudgetTest GI.FiniteAlgebra.Transport WreathAction

universe u v
variable {F V C T : Type*} {H : Type u} [Field F] [Group H] [Group T] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {M Y : Subgroup H} {U : Submodule F V}
  {G X : Type v} [Group G] [DecidableEq G] [DecidableEq X]
  (E : D.Corrections M U) (w : M →* Wreath G X) (t : ℕ) (xs : List X)
  (s : List (D.batchGroup M U)) (x y : U) (hu : U = D.orbitSpan Y x.val)
  (hc : D.Commutes Y M)
  (ψ : T →* Y) (a : E.ArchiveOver w t xs s x y hu hc ψ)
  [Finite M] [Finite X] (hs : listGroup s = ⊤) (hx : ∀ i, i ∈ xs)
  (hn : xs.length = Nat.card X) (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t)

include hs hn hl in
theorem reads_over {r : Row X} (hr : r ∈ rows xs t) (g : D.batchGroup M U) (v : T) :
    Serves w a.data r g v ↔
      E.passes x y g (ψ v).val (E.testAlgebra (kernel (D.batchMap U w) r)) := by
  let : Finite (D.batchGroup M U) := batch_finite
  constructor
  · rintro ⟨b,q,hq,ha,hv⟩
    obtain ⟨z,hz⟩ := a.valid _ hq
    change (E.issue w x y hu hc (r,b)).Over ψ at z
    change z.answer = q at hz
    rw [← hz,z.sound,Set.mem_preimage,issue_iff] at hv
    exact (E.passes_coset x y (ψ v).val ha).mpr hv
  · intro hp
    obtain ⟨b,ha,hg⟩ := covers (D.batchMap U w) xs t s hn
      (fun i => (restricted_image w i).trans (hl i)) hs hr g
    obtain ⟨z,hz⟩ := a.get ha
    refine ⟨b,_,hz,hg,?_⟩
    rw [z.sound,Set.mem_preimage,issue_iff]
    exact (E.passes_coset x y (ψ v).val hg).mp hp

def overTable : Table (D.batchGroup M U × T) (Eligible X t) :=
  fun i j => ((MonoidHom.id _).prodMap ψ) ⁻¹' E.table w t x y i j

omit [Finite M] [Finite X] [DecidableEq G] [DecidableEq X] in
include hu hc in
theorem over_compatible :
    Compatible (leftAction (D := D) (U := U) (T := T) w t) (E.overTable w t x y ψ) := by
  have ht := E.table_compatible hu hc w t x y
  constructor
  · exact fun _ _ _ he => ht.moves he
  · intro i i' j j' g h k hg hh hk
    change ((MonoidHom.id _).prodMap ψ) (g*h⁻¹*k) ∈ E.table w t x y i j'
    rw [map_mul,map_mul,map_inv]
    exact ht.ternary hg hh hk

include hs hx hn hl in
theorem entry_over (i j : Eligible X t) :
    answers (entry w t xs s a.data i j) = E.overTable w t x y ψ i j := by
  let : Finite (D.batchGroup M U) := batch_finite
  have hg := generated (D.batchMap U w) i.val s _ t hs hn
    (fun i => (restricted_image w i).trans (hl i))
  have hj : j.val ∈ rows xs t := (mem_rows _ _ hx _).mpr (hn.symm ▸ j.property)
  have he : (⋃ b ∈ pieces w t xs s a.data i j, answers b) = E.overTable w t x y ψ i j := by
    ext p
    rw [pieces_iff _ _ _ _ _ _ _ hg,E.reads_over w t xs s x y hu hc ψ a hs hn hl hj]
    rfl
  have hT := (E.over_compatible w t x y hu hc ψ).ternary.entry i j
  rw [← he] at hT
  exact (GeneratorCoset.merge_correct _ hT).trans he

end GI.Position.Batches.Context.Corrections
