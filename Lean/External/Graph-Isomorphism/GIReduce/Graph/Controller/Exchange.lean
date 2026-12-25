module

public import GIReduce.Graph.Controller.Matching

@[expose] public section

/-!
# Exchange for a greedy successful comparison

In any extension of the current matching, the unused target has a
free preimage. Swapping it with the current source preserves all
previous assignments and every required isomorphism type.
-/

namespace GI.Graph.Greedy.Matching

open SimpleGraph

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {p : Matching G H}
  {c : G.ConnectedComponent} {u : Target H c}

theorem insert_viable (h : p.Viable) (unused : p.Unused u.1) :
    (p.insert u unused).Viable := by
  classical
  intro iso
  obtain ⟨π,ok,old⟩ := h iso
  let b := π.symm u.1
  have back : π b = u.1 := π.apply_symm_apply _
  let σ := (Equiv.swap c b).trans π
  have pick : σ c = u.1 := by simp [σ,back]
  have other {x : G.ConnectedComponent} (hc : x ≠ c) (hb : x ≠ b) : σ x = π x := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne hc hb]
  refine ⟨σ,?_,?_⟩
  · intro x
    by_cases hx : x = c
    · subst x
      rw [pick]
      exact ⟨u.2⟩
    by_cases hy : x = b
    · subst x
      have replace : σ b = π c := by simp [σ]
      rw [replace]
      have g := ok b
      rw [back] at g
      obtain ⟨f⟩ := g
      obtain ⟨k⟩ := ok c
      exact ⟨k.comp (u.2.symm.comp f)⟩
    rw [other hx hy]
    exact ok x
  · intro x z hz
    change nextImage u p x = some z at hz
    by_cases hx : c = x
    · subst x
      rw [next_same] at hz
      exact pick.trans (congrArg Sigma.fst (Option.some.inj hz))
    rw [next_other u p hx] at hz
    have hb : x ≠ b := by
      rintro rfl
      exact unused b z hz ((old _ _ hz).symm.trans back)
    exact (other (Ne.symm hx) hb).trans (old x z hz)

theorem available (h : p.Extendible) (free : p.Free c) :
    ∃ z : H.ConnectedComponent, p.Unused z ∧ Nonempty (c.toSimpleGraph ≃g z.toSimpleGraph) := by
  obtain ⟨π,ok,old⟩ := h
  refine ⟨π c,?_,ok _⟩
  intro x y hy eq
  have hxc := π.injective ((old x y hy).trans eq)
  subst x
  rw [show p.image c = none from free] at hy
  contradiction

end GI.Graph.Greedy.Matching
