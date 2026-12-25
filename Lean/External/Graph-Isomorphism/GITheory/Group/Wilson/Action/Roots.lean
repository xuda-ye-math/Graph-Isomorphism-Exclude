module

public import GITheory.Group.Wilson.Action.Short.Basic

@[expose] public section

/-!
# Cyclic indexing of the large Ree root groups

The short groups at even positions have two parameters. At odd
positions the second parameter is ignored. Conjugating by the turn
raises the index by two. Ambient roots are defined before restricting
to the concrete generated group.
-/

namespace GI.Wilson

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F}

theorem spin_one (j : ℕ) : spin F j 1 = 1 := by simp [spin]

theorem spin_mul (j : ℕ) (g h : Ambient F) :
    spin F j (g*h) = spin F j g * spin F j h := by
  simp [spin,mul_assoc]

theorem spin_inv (j : ℕ) (g : Ambient F) :
    spin F j g⁻¹ = (spin F j g)⁻¹ := by
  simp [spin,mul_assoc]

theorem long_inv (τ : F ≃+* F) (a : F) : (long τ a)⁻¹ = long τ a := by
  apply inv_eq_of_mul_eq_one_right
  rw [← long_add,CharTwo.add_self_eq_zero,long_zero]

def turns (i : Fin 16) : ℕ :=
  if i.val % 2 = 0 then i.val / 2 else (i.val + 9) / 2 % 8

def rootElt (hτ : Twist τ) (i : Fin 16) (a b : F) : Ambient F :=
  spin F (turns i) (if i.val % 2 = 0 then swift hτ a b else long τ a)

theorem rootElt_zero (hτ : Twist τ) (i : Fin 16) : rootElt hτ i 0 0 = 1 := by
  simp [rootElt,swift_zero,long_zero,spin_one]

theorem rootElt_short (hτ : Twist τ) (a b : F) : rootElt hτ 0 a b = swift hτ a b := by
  change spin F 0 (swift hτ a b) = _
  rw [spin_zero]

theorem rootElt_long (hτ : Twist τ) (a b : F) : rootElt hτ 7 a b = long τ a := by
  change spin F 0 (long τ a) = _
  rw [spin_zero]

theorem rootElt_mul (hτ : Twist τ) (i : Fin 16) (a b c d : F) :
    rootElt hτ i a b * rootElt hτ i c d = rootElt hτ i (a+c) (b+d+a*τ c) := by
  rw [rootElt,rootElt,rootElt,← spin_mul]
  split
  · rw [swift_mul]
  rw [long_add]

theorem rootElt_inv (hτ : Twist τ) (i : Fin 16) (a b : F) :
    (rootElt hτ i a b)⁻¹ = rootElt hτ i a (b+a*τ a) := by
  rw [rootElt,rootElt,← spin_inv]
  split
  · rw [swift_inv]
  rw [long_inv]

def ambientX (hτ : Twist τ) (i : Fin 16) : Subgroup (Ambient F) where
  carrier := {g | ∃ a b, rootElt hτ i a b = g}
  one_mem' := ⟨0,0,rootElt_zero hτ i⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨_,_,(rootElt_mul hτ i a b c d).symm⟩
  inv_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨_,_,(rootElt_inv hτ i a b).symm⟩

def X (hτ : Twist τ) (i : Fin 16) : Subgroup (group τ) :=
  (ambientX hτ i).subgroupOf (group τ)

theorem mem_X (hτ : Twist τ) (i : Fin 16) (g : group τ) :
    g ∈ X hτ i ↔ ∃ a b, rootElt hτ i a b = g.val := Iff.rfl

theorem mem_ambientX (hτ : Twist τ) (i : Fin 16) (g : Ambient F) :
    g ∈ ambientX hτ i ↔ ∃ a b, rootElt hτ i a b = g := Iff.rfl

end GI.Wilson
