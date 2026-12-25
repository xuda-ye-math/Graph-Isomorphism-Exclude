module

public import GITheory.Position.Batches.Alignment
public import GITheory.Position.Batches.Compatible
public import GITheory.Table.Branches

@[expose] public section

/-!
# The actual part of one independent product branch

A branch splits if each of its elements has some decomposition into a
complement element, a batch element and the chosen tail. No converse
is assumed. The exact cell on the branch is obtained by intersecting
the independent candidates with the branch itself. The complement can
be the whole group or a supplied projection of the actual subgroup.
-/

namespace GI.Position.Batches

open Module WreathAction

universe v

variable {F H V C L T : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V] [Group L] [Group T]
  {G X : Type v} [Group G] [DecidableEq X] {w : H →* Wreath G X}
  {D : Context F H V C} {t : ℕ} {U W : Submodule F V} {z : H} {d : Cˣ}

def alignedTarget (hz : U.map (D.move z d).toLinearMap = W) (y : W) : U :=
  ((D.move z d).ofSubmodules U W hz).symm y

theorem alignedTarget_apply (hz : U.map (D.move z d).toLinearMap = W) (y : W) :
    D.move z d (alignedTarget hz y).val = y.val := by
  rw [alignedTarget,← LinearEquiv.ofSubmodules_apply _ hz,LinearEquiv.apply_symm_apply]

namespace Family

variable (A : Family D w t) (x y : V) (E : A.Choices x) (η : L →* H)
    {B B' : Finset X} (ψ : T →* A.Y B) (q : GeneratorCoset L)

structure Split (B' : Finset X) : Prop where
  moves : ∀ l ∈ q.solutions, (subsets w).act B (η l) = B'
  factors : ∀ l ∈ q.solutions, ∃ v : T, ∃ m : withinBatch w B,
    (ψ v).val * m.val * η q.rep = η l

abbrev Eligible (B : Finset X) := D.batchGroup (withinBatch w B) (A.space x B)

abbrev combined (ψ : T →* A.Y B) : T →* H := (A.Y B).subtype.comp ψ

theorem combined_commute [Fintype X] (hw : Function.Injective w)
    (hy : A.Y B ≤ (slots w).lock B) (g : A.Eligible x B) (v : T) :
    Commute g.val (A.combined ψ v) := by
  have hs : (slots w).support (withinBatch w B) ⊆ B := by
    intro i hi
    by_contra hn
    exact (Slots.mem_support _ |>.mp hi) (fun k hk => hk i hn)
  exact WreathAction.commute w hw hs g.property.1 (hy (ψ v).property)

theorem no_alignment (h : A.Split η ψ q B')
    (hf : ∀ m : withinBatch w B, ¬D.aligns (A.space x B) (A.space y B') (m.val * η q.rep)) :
    q.solutions ∩ A.cell x y E η B B' = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro l ⟨hl,_,he⟩
  obtain ⟨v,m,hm⟩ := h.factors l hl
  rw [← hm] at he
  exact hf m (D.alignment_required (x := A.source x B) rfl (ψ v) _ _ he)

variable (m₀ : withinBatch w B)
  (hz : (A.space x B).map (D.move (m₀.val * η q.rep) d).toLinearMap = A.space y B')

def goal : A.space x B := alignedTarget hz (A.source y B')

def success (g : A.Eligible x B) (v : T) : Prop :=
  (E B).passes (A.source x B) (A.goal x y η q m₀ hz) g (A.combined ψ v)
    ((E B).extraFor (trim w B) t A.scheme)

theorem branch_iff (hb : B ∈ A.batches) (h : A.Split η ψ q B') (l : L) (hl : l ∈ q.solutions) :
    l ∈ A.cell x y E η B B' ↔ ∃ g v, A.success x y E η ψ q m₀ hz g v ∧
      A.combined ψ v * g.val * (m₀.val * η q.rep) = η l := by
  have hy : D.move (m₀.val * η q.rep) d (A.goal x y η q m₀ hz).val = y :=
    alignedTarget_apply hz (A.source y B')
  have hc := (E B).aligned A.scheme t (x := A.source x B) rfl (A.commutes B hb) hz hy
  constructor
  · intro he
    obtain ⟨v,m,hm⟩ := h.factors l hl
    let a := m*m₀⁻¹
    have ha : (ψ v).val*a.val*(m₀.val * η q.rep) = η l := by
      simp only [a,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,inv_mul_cancel_left]
      rwa [mul_assoc] at hm
    have he' := he.2
    rw [← ha] at he'
    have hg := D.eligible (x := A.source x B) rfl (ψ v) a hz he'
    exact ⟨⟨a.val,hg⟩,v,(hc _ (ψ v)).mp he',ha⟩
  · rintro ⟨g,v,hv,he⟩
    exact ⟨h.moves _ hl,he ▸ (hc g (ψ v)).mpr hv⟩

theorem cell_ternary (B B' : Finset X) : TernaryClosed (A.cell x y E η B B') :=
  fun _ _ _ hg hh hk => (A.compatible x y E η).ternary hg hh hk

end Family
end GI.Position.Batches
