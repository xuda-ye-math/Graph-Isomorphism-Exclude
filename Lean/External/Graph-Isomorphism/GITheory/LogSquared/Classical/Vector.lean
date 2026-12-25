module

public import GITheory.LogSquared.Classical.Select

@[expose] public section

/-!
# Selecting a short orbit in fixed coordinates

Supply a normalized prime-field coordinate, a coordinate order and any
spanning list. The scan keeps the length fixed and the last operation
reads the first nonzero vector. No orbit comparison is used.
-/

namespace GI.LogSquared.Classical.Natural
open Module Matrix

variable {p : ℕ} [Fact p.Prime] {F K V : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] [Field K] [AddCommGroup V] [Module K V] [DecidableEq V]
    [FiniteDimensional K V] [Nontrivial V] {l : Dual (ZMod p) F}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

def firstVector (l : Dual (ZMod p) F)
    (ρ : SpecialLinearGroup (Unit ⊕ Ix n) F →* (V ≃ₗ[K] V)) (s : List V) : Option V :=
  (scan l n (Pair.ofFull ρ) s).find? (fun x => decide (x ≠ 0))

theorem firstVector_spec (hn : 1 ≤ n) (hp : (p : K) ≠ 0) (hl : l 1 = 1)
    (ρ : SpecialLinearGroup (Unit ⊕ Ix n) F →* (V ≃ₗ[K] V))
    {s : List V} (hs : Spans K s) :
    ∃ x, firstVector l ρ s = some x ∧ x ≠ 0 ∧ Covered (images ρ x) ((finrank K V)^18) := by
  obtain ⟨⟨y,hy,hne⟩,ha⟩ := scan_spec hp hl n (Pair.ofFull ρ) hs
  unfold firstVector
  cases he : (scan l n (Pair.ofFull ρ) s).find? (fun x => decide (x ≠ 0)) with
  | none => exact (List.find?_eq_none.mp he y hy (decide_eq_true hne)).elim
  | some x =>
    have hx := List.find?_some he
    refine ⟨x,rfl,of_decide_eq_true hx,?_⟩
    have hi : 2 ≤ Fintype.card (Ix n) := by rw [ix_card]; omega
    let _ : Nontrivial (Ix n) := Fintype.one_lt_card_iff_nontrivial.mp hi
    obtain ⟨m,hnm,hr⟩ := (ha x (List.mem_of_find?_eq_some he)).full
    by_cases ha : (Pair.ofFull ρ).Active
    · obtain ⟨u,y,hy⟩ := ha
      obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod p)
        (show u ≠ 0 from by rintro rfl; exact hy (zero _ _))
      have hk : f ≠ 0 := fun he => zero_ne_one (α := ZMod p) (by rw [he] at hf; exact hf)
      obtain ⟨hw,hd⟩ := (Pair.ofFull ρ).drop hp hy hk
      have pos : 0 < finrank K (cell (Pair.ofFull ρ).translation f) :=
        Nat.pos_of_ne_zero fun hz => hw (Submodule.finrank_eq_zero.mp hz)
      have hpq := Nat.card_le_card_of_injective _ (algebraMap (ZMod p) F).injective
      rw [Nat.card_zmod] at hpq
      have hpr : Nat.Prime p := Fact.out
      exact hnm.mono (hr.polynomial hpr.pos (hpr.two_le.trans hpq) hpq hi pos hd)
    exact (Covered.singleton x (f := images ρ x) (fun g => by
      rw [images,inactive ρ ha]; rfl)).mono (Nat.pow_pos finrank_pos)

def vector (l : Dual (ZMod p) F) (e : Unit ⊕ Ix n ≃ ι)
    (ρ : SpecialLinearGroup ι F →* (V ≃ₗ[K] V)) (s : List V) : Option V :=
  firstVector l (ρ.comp (SpecialLinearGroup.reindex F e).toMonoidHom) s

theorem vector_spec (hn : 1 ≤ n) (hp : (p : K) ≠ 0) (hl : l 1 = 1)
    (e : Unit ⊕ Ix n ≃ ι) (ρ : SpecialLinearGroup ι F →* (V ≃ₗ[K] V))
    {s : List V} (hs : Spans K s) :
    ∃ x, vector l e ρ s = some x ∧ x ≠ 0 ∧ Covered (images ρ x) ((finrank K V)^18) := by
  let E := SpecialLinearGroup.reindex F e
  obtain ⟨x,hx,hne,hb⟩ := firstVector_spec hn hp hl (ρ.comp E.toMonoidHom) hs
  refine ⟨x,hx,hne,hb.pull id (fun a => ?_)⟩
  obtain ⟨b,rfl⟩ := E.surjective a
  exact ⟨b,rfl⟩

end GI.LogSquared.Classical.Natural

