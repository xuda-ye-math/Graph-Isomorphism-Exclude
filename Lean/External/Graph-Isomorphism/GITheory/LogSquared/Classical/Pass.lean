module

public import GITheory.LogSquared.Classical.Scan

@[expose] public section

/-!
# The zero test detects the branch on a spanning list
-/

namespace GI.LogSquared.Classical.Natural
open Module

variable {p : ℕ} [Fact p.Prime] {F K V : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] [Field K] [AddCommGroup V] [Module K V] [DecidableEq V]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Pair (Unit ⊕ ι) F K V) {l : Dual (ZMod p) F}

theorem pass_idle (ha : ¬ P.Active) (s : List V) : pass l P s = s := by
  have h : ∀ u y, act P.translation u y = y := fun u y => by_contra fun hn => ha ⟨u,y,hn⟩
  simp only [pass,List.forall_mem_map,project_trivial P.translation _ _ h,implies_true,ite_true]

theorem pass_active [Nonempty ι] [FiniteDimensional K V] (ha : P.Active)
    (hp : (p : K) ≠ 0) (hl : l 1 = 1) {s : List V} (hs : Spans K s) :
    Nontrivial (P.nextSpace l) ∧
      ∃ t : List (P.nextSpace l), Spans K t ∧ pass l P s = t.map (P.nextSpace l).subtype := by
  obtain ⟨v,y,hy⟩ := ha
  have he := coordinate_one (ι := ι) hl
  have hf : coordinate (ι := ι) l ≠ 0 := fun hn => zero_ne_one (α := ZMod p) (by
    rw [hn] at he
    exact he)
  let _ : Nontrivial (P.nextSpace l) := Submodule.nontrivial_iff_ne_bot.mpr (P.drop hp hy hf).1
  let g := restrictProject P.translation (coordinate l) (fun _ => 1) he
  have ht : Spans K (s.map g) := hs.image g (project_onto _ _ _ he hp)
  refine ⟨inferInstance,_,ht,?_⟩
  have eq : (s.map g).map (P.nextSpace l).subtype =
      s.map (project P.translation (coordinate l) (fun _ => 1)) := by
    rw [List.map_map]
    rfl
  obtain ⟨x,hx,hn⟩ := ht.nonzero
  simp only [pass,← eq]
  exact ite_eq_right (fun hz => hn (Subtype.ext (hz _ (List.mem_map_of_mem hx))))

end GI.LogSquared.Classical.Natural

