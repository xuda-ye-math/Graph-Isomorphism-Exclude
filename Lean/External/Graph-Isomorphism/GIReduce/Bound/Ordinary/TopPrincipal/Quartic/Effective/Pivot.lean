module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Entries

@[expose] public section

/-!
# A nonzero entry of the distinguished tensor projector

Any pivot returned by the scan splits as a nonzero row factor times
a nonzero column factor. This gives a common normalization for every
tensor coordinate without constructing a global intertwiner.
-/

namespace GI.Vector.Coordinates.Decompose.Effective.Input

open Module GI.FiniteAlgebra

variable {F X R : Type} [Field F] [DecidableEq F] [DecidableEq R] {I : X → Type}
    (D : Input F X R I)

def entry (r c : R) :=
  lookup r ((D.applySlots D.anchor D.anchor (spike c) D.slots).run arithmetic)

def Found (z : Pivot R F) := z.value = D.entry z.row z.col ∧ z.value ≠ 0

theorem scan_spec (pairs : List (R × R)) :
    match (D.scan pairs).run arithmetic with
    | none => ∀ q ∈ pairs, D.entry q.1 q.2 = 0
    | some z => D.Found z := by
  induction pairs with
  | nil => simp only [scan,Query.run,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  | cons pair pairs ih =>
    rcases pair with ⟨r,c⟩
    rw [scan,Query.run_bind,Query.run,arithmetic]
    by_cases h : D.entry r c = 0
    · have he : decide (D.entry r c ≠ 0) = false := by simp [h]
      unfold entry at he
      rw [he]
      cases hz : (D.scan pairs).run arithmetic with
      | none =>
        rw [hz] at ih
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · exact h
        exact ih q hq
      | some z => rwa [hz] at ih
    · have he := decide_eq_true h
      unfold entry at he
      rw [he]
      exact ⟨rfl,h⟩

variable {G U : Type} [Group G] [AddCommGroup U] [Module F U]
    {V : X → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {ρ : LinearRight F G U} {π : G →* Equiv.Perm X}
    (S : System ρ π V) (a : Basis R F U) (b : ∀ i, Basis (I i) F (V i))

omit [DecidableEq F] in
theorem spike_eq (c : R) : spike c = ⇑(a.repr (a c)) := by
  funext r
  by_cases h : r = c
  · simp [spike,h]
  simp [spike,h]

variable [Fintype R] [Fintype X] [DecidableEq X] [∀ i, DecidableEq (I i)]
    [Module.Finite F U] [Nontrivial U] [∀ i, Module.Finite F (V i)]
    (h : D.Valid S a b)

include h in
theorem entry_factor (r c : R) :
    D.entry r c =
      (Basis.piTensorProduct b).repr (Units.tensorIso S (a c)) D.anchor *
      a.repr ((Units.tensorIso S).symm (Basis.piTensorProduct b D.anchor)) r := by
  rw [entry,spike_eq a]
  exact D.evaluate S a b h _ _ _ _

include h in
theorem entry_nonzero : ∃ r c, D.entry r c ≠ 0 := by
  let e := Units.tensorIso S
  let B := Basis.piTensorProduct b
  have hc : ∃ c, B.repr (e (a c)) D.anchor ≠ 0 := by
    by_contra! he
    have hzero : (B.coord D.anchor).comp e.toLinearMap = 0 :=
      a.ext fun c => he c
    have hu := LinearMap.congr_fun hzero (e.symm (B D.anchor))
    simp at hu
  obtain ⟨c,hc⟩ := hc
  have hr : ∃ r, a.repr (e.symm (B D.anchor)) r ≠ 0 := by
    by_contra! he
    apply B.ne_zero D.anchor
    apply e.symm.injective
    exact a.ext_elem fun r => by rw [he r,map_zero,map_zero]; rfl
  obtain ⟨r,hr⟩ := hr
  exact ⟨r,c,by rw [D.entry_factor S a b h]; exact mul_ne_zero hc hr⟩

include h in
theorem locate_spec : ∃ z, D.locate.run arithmetic = some z ∧ D.Found z := by
  have he := D.scan_spec (D.rows ×ˢ D.rows)
  unfold locate
  cases hz : (D.scan (D.rows ×ˢ D.rows)).run arithmetic with
  | none =>
    rw [hz] at he
    obtain ⟨r,c,hn⟩ := D.entry_nonzero S a b h
    exact (hn (he (r,c) (List.mem_product.mpr ⟨h.rows.full _,h.rows.full _⟩))).elim
  | some z => exact ⟨z,rfl,by rwa [hz] at he⟩

include h in
theorem factors (z : Pivot R F) (hz : D.Found z) :
    let e := Units.tensorIso S
    let B := Basis.piTensorProduct b
    let c := B.repr (e (a z.col)) D.anchor
    let r := a.repr (e.symm (B D.anchor)) z.row
    z.value = c * r ∧ c ≠ 0 ∧ r ≠ 0 := by
  have he := hz.1.trans (D.entry_factor S a b h _ _)
  have hn := hz.2
  rw [he] at hn
  exact ⟨he,(mul_ne_zero_iff.mp hn).1,(mul_ne_zero_iff.mp hn).2⟩

end GI.Vector.Coordinates.Decompose.Effective.Input
