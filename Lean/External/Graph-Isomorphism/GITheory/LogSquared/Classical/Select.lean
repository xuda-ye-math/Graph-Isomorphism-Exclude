module

public import GITheory.LogSquared.Classical.Pass
public import GITheory.LogSquared.Classical.Ambient
public import GITheory.LogSquared.Classical.Routes

@[expose] public section

/-!
# A nonzero output with a certified index bound

The argument follows the scan on the current cell. The algorithm
itself always evaluates group elements on the original space.
-/

namespace GI.LogSquared.Classical.Natural
open Module Matrix

variable {p : ℕ} [Fact p.Prime] {F K V : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] [Field K] [AddCommGroup V] [Module K V] [DecidableEq V]
    [FiniteDimensional K V] [Nontrivial V] {l : Dual (ZMod p) F}

theorem scan_spec (hp : (p : K) ≠ 0) (hl : l 1 = 1) (n : ℕ) (P : Pair (Ix n) F K V)
    {s : List V} (hs : Spans K s) :
    (∃ x ∈ scan l n P s, x ≠ 0) ∧ ∀ x ∈ scan l n P s, Accounted p P x := by
  induction n generalizing V with
  | zero => exact ⟨hs.nonzero,fun x _ => base p P x⟩
  | succ n ih =>
    let Q : Pair (Unit ⊕ Ix n) F K V := P
    have eq : scan l (n+1) P s = scan l n (Pair.ofFull Q.linear) (pass l Q s) := rfl
    rw [eq]
    by_cases ha : Q.Active
    · obtain ⟨hnt,t,ht,he⟩ := pass_active Q ha hp hl hs
      let _ : Nontrivial (Q.nextSpace l) := hnt
      obtain ⟨⟨x,hx,hne⟩,hb⟩ := ih (Q.child l) ht
      rw [he,Respects.scan l _ n (respects_child l Q)]
      refine ⟨⟨_,List.mem_map_of_mem hx,fun hz => hne (Subtype.ext hz)⟩,?_⟩
      intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact Accounted.ascend Q ha hp hl (hb z hz)
    rw [pass_idle Q ha]
    obtain ⟨hn,hb⟩ := ih (Pair.ofFull Q.linear) hs
    exact ⟨hn,fun x hx => Accounted.skip Q ha (hb x hx)⟩

end GI.LogSquared.Classical.Natural

