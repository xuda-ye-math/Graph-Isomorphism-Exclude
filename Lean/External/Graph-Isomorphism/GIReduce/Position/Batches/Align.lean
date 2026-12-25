module

public import GIReduce.Position.Batches.SpanTest

@[expose] public section

/-!
# Scanning the batch group for an alignment

One pass over the list of batch elements finds an alignment with a
given tail, or certifies that the entire independent product is empty.
A second scan at the source gives the normalized correction function
and enumerates exactly the eligible elements.
-/

noncomputable section

namespace GI.Position.Batches.Context

open GI.FiniteAlgebra Module

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) {p k m n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (d : Basis (Fin k) (ZMod p) F) (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (rs ts : List V) {M Y : Subgroup H} (ms : List M) (h₀ : H)
  [DecidableEq F] {U W : Submodule F V} (hr : rowSpan F rs = U) (ht : rowSpan F ts = W)

def firstAlignment : Option (M × Cˣ) :=
  ms.findSome? fun l => (D.correction d a b rs ts (l.val*h₀)).map (Prod.mk l)

include hr ht in
theorem firstAlignment_some {l : M} {u : Cˣ}
    (h : D.firstAlignment d a b rs ts ms h₀ = some (l,u)) :
    U.map (D.move (l.val*h₀) u).toLinearMap = W := by
  obtain ⟨_,m,_,_,he,_⟩ := List.findSome?_eq_some_iff.mp h
  obtain ⟨v,hv,hp⟩ := Option.map_eq_some_iff.mp he
  cases hp
  rw [← hr,← ht]
  exact D.correction_some d a b _ _ _ hv

include hr ht in
theorem firstAlignment_none (hm : ∀ l, l ∈ ms)
    (h : D.firstAlignment d a b rs ts ms h₀ = none) {x : U} (hu : U = D.orbitSpan Y x.val)
    (R : Subalgebra F (RowEnd F U)) (y : V) (v : Y) (l : M) :
    ¬D.entry R x W y (v.val*l.val*h₀) := by
  intro he
  have hna := Option.map_eq_none_iff.mp (List.findSome?_eq_none_iff.mp h l (hm l))
  have hyes := D.alignment_required hu v _ _ he
  rw [← hr, ← ht, ← D.correction_iff d a b, hna] at hyes
  exact Bool.false_ne_true hyes

include hr in
theorem stabilizes_iff (l : M) :
    (D.correction d a b rs rs l.val).isSome ↔ l.val ∈ D.batchGroup M U := by
  rw [D.correction_iff,hr,D.batchGroup_iff,and_iff_right l.property]
  rfl

section Select

variable (N : Subgroup H) (ok : M → Bool) (hok : ∀ l : M, ok l ↔ l.val ∈ N)

def select : List N :=
  (ms.filter ok).pmap (P := fun l => l.val ∈ N)
    (fun l hl => ⟨l.val,hl⟩) (fun l hl => (hok l).mp (List.mem_filter.mp hl).2)

theorem select_complete (hm : ∀ l, l ∈ ms) (hn : N ≤ M) (g : N) :
    g ∈ select ms N ok hok := by
  let l : M := ⟨g.val,hn g.property⟩
  exact List.mem_pmap.mpr ⟨l,List.mem_filter.mpr ⟨hm l,(hok l).mpr g.property⟩,rfl⟩

theorem select_length : (select ms N ok hok).length ≤ ms.length := by
  rw [select,List.length_pmap]
  exact List.length_filter_le _ _

end Select

def listEligible : List (D.batchGroup M U) :=
  select ms _ (fun l => (D.correction d a b rs rs l.val).isSome)
    (D.stabilizes_iff d a b rs hr)

theorem listEligible_complete (hm : ∀ l, l ∈ ms) (g : D.batchGroup M U) :
    g ∈ D.listEligible d a b rs ms hr :=
  select_complete ms _ _ _ hm inf_le_left g

theorem listEligible_length : (D.listEligible d a b rs ms hr).length ≤ ms.length :=
  select_length _ _ _ _

include hr in
def chooseLifts [DecidableEq H] (M : Subgroup H) : D.Corrections M U where
  coeff g := if g = 1 then 1 else (D.correction d a b rs rs g.val).getD 1
  identity := by simp
  carries g := by
    split
    · subst g
      rw [Subgroup.coe_one,D.move_id]
      exact Submodule.map_id U
    · let l : M := ⟨g.val,g.property.1⟩
      obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp ((D.stabilizes_iff d a b rs hr l).mpr g.property)
      change D.correction d a b rs rs g.val = some u at hu
      have he := D.correction_some d a b rs rs g.val hu
      rw [hr] at he
      rw [hu]
      exact he

end GI.Position.Batches.Context
