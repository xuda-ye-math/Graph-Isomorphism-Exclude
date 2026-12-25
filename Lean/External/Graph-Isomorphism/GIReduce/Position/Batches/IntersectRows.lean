module

public import GIReduce.Position.Batches.SelectRow
public import GIReduce.Position.Batches.Conjunction

@[expose] public section

/-!
# Recombination over the actual complementary subgroup

For one batch element, intersect the saved cosets selected by each row.
The cyclic-space recombination theorem identifies this intersection
with the single test over the full intersection of the row algebras.
-/

namespace GI.Position.Batches.Context.Corrections

open BudgetTest GI.FiniteAlgebra.Transport WreathAction Coupling

universe u v
variable {F V C T : Type*} {H : Type u} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] [Group T]
  {D : Context F H V C} {M Y : Subgroup H} {U : Submodule F V}
  {G X : Type v} [Group G] [DecidableEq G] [DecidableEq X]
  (E : D.Corrections M U) (w : M →* Wreath G X) (t : ℕ) (xs : List X)
  (s : List (D.batchGroup M U)) (x y : U) (hu : U = D.orbitSpan Y x.val)
  (hc : D.Commutes Y M) (ψ : T →* Y)
  (a : E.ArchiveOver w t xs s x y hu hc ψ) (g : D.batchGroup M U)
  (f : ∀ p : Pair T, p.Reply)

def intersectRows : Query (Pair.Reply (H := T)) (Option (GeneratorCoset T)) :=
  Coupling.intersect ((rows xs t).map (E.selectRow w t xs s x y hu hc ψ a g))

theorem intersectRows_count :
    ((E.intersectRows w t xs s x y hu hc ψ a g).requests f).length ≤
      (rows xs t).length - 1 := by
  rw [intersectRows]
  exact (intersect_count f _).trans (by rw [List.length_map])

theorem intersectRows_short : Short ((E.intersectRows w t xs s x y hu hc ψ a g).run f) := by
  apply intersect_short
  intro b hb
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
  exact E.selectRow_short w t xs s x y hu hc ψ a g r

variable [Finite M] [Finite X] (hs : listGroup s = ⊤) (hx : ∀ i, i ∈ xs)
    (hn : xs.length = Nat.card X) (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t)

include hs hx hn hl in
theorem intersectRows_iff {I : Finset X} (hI : I.Nonempty) (ht : I.card ≤ t) (v : T) :
    v ∈ answers ((E.intersectRows w t xs s x y hu hc ψ a g).run f) ↔
      E.passes x y g (ψ v).val (E.extraFor w t .budget) := by
  have hne := tests_nonempty (D := D) (U := U) w .budget hI ht
  have hr : rows xs t ≠ [] := by
    obtain ⟨L,hL⟩ := hne
    obtain ⟨r,hr,_⟩ := (budget_list w t xs hx hn L).mp hL
    exact List.ne_nil_of_mem hr
  rw [intersectRows,intersect_iff f v _ (by simpa using hr),List.forall_mem_map,
    E.recombine x y g (ψ v).val hu hc _ hne _ (E.mem_extraFor w t .budget)]
  constructor
  · intro h L hL
    obtain ⟨r,he,rfl⟩ := (budget_list w t xs hx hn L).mp hL
    exact (E.selectRow_iff w t xs s x y hu hc ψ a g r hs hn hl he v).mp (h r he)
  · intro h r he
    exact (E.selectRow_iff w t xs s x y hu hc ψ a g r hs hn hl he v).mpr
      (h _ ((budget_list w t xs hx hn _).mpr ⟨r,he,rfl⟩))

end GI.Position.Batches.Context.Corrections
