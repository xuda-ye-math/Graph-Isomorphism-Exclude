module

public import GITheory.LogSquared.Classical.Scan

@[expose] public section

/-!
# Compatibility with the ambient representation
-/

namespace GI.LogSquared.Classical.Natural
open Module

variable {p : ℕ} [Fact p.Prime] {F K V W : Type*} [Field F]
    [Algebra (ZMod p) F] [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {ι : Type} [Fintype ι] [DecidableEq ι]
    (l : Dual (ZMod p) F) (i : V →ₗ[K] W)

structure Respects (P : Pair ι F K V) (Q : Pair ι F K W) : Prop where
  inj : Function.Injective i
  move : ∀ u x, i (act P.translation u x) = act Q.translation u (i x)
  lin : ∀ a x, i (P.linear a x) = Q.linear a (i x)

variable {P : Pair (Unit ⊕ ι) F K V} {Q : Pair (Unit ⊕ ι) F K W}

theorem Respects.next (h : Respects i P Q) :
    Respects i (Pair.ofFull P.linear) (Pair.ofFull Q.linear) :=
  ⟨h.inj,fun _ x => h.lin _ x,fun _ x => h.lin _ x⟩

theorem respects_child (P : Pair (Unit ⊕ ι) F K V) :
    Respects (P.nextSpace l).subtype (P.child l) (Pair.ofFull P.linear) :=
  ⟨Subtype.val_injective,fun _ _ => rfl,fun _ _ => rfl⟩

variable [Fintype F]

theorem Respects.project (h : Respects i P Q) (x : V) :
    i (Classical.project P.translation (coordinate l) (fun _ => 1) x) =
      Classical.project Q.translation (coordinate l) (fun _ => 1) (i x) := by
  simp only [project_apply,map_sub,map_nsmul,avg,gather_apply,map_sum,h.move]

variable [DecidableEq V] [DecidableEq W]

theorem Respects.pass (h : Respects i P Q) (s : List V) :
    Natural.pass l Q (s.map i) = (Natural.pass l P s).map i := by
  let t := s.map (Classical.project P.translation (coordinate l) (fun _ => 1))
  have he : (s.map i).map (Classical.project Q.translation (coordinate l) (fun _ => 1)) =
      t.map i := by
    simp only [t,List.map_map,Function.comp_def,h.project l i]
  have hz : (∀ y ∈ t.map i, y = 0) ↔ (∀ x ∈ t, x = 0) := by
    simp only [List.forall_mem_map, map_eq_zero_iff i h.inj]
  simp only [Natural.pass,he,hz]
  split <;> rfl

theorem Respects.scan (n : ℕ) {P : Pair (Ix n) F K V} {Q : Pair (Ix n) F K W}
    (h : Respects i P Q) (s : List V) :
    Natural.scan l n Q (s.map i) = (Natural.scan l n P s).map i := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Natural.scan,Natural.scan,Respects.pass l i (ι := Ix n) h]
    exact ih (Respects.next i (ι := Ix n) h) _

end GI.LogSquared.Classical.Natural

