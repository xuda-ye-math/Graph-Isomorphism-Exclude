module

public import GITheory.LogSquared.Classical.FixedFamily
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Marking labels by natural vectors

An inclusion of stabilizers is enough. We never enumerate the labels
of the module over the extension field. Padding to a common length
enables a single fixed-space computation on the ground field.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module Submodule

variable (G A I : Type*) [Group G] [MulAction G A] [MulAction G I]

def Marked (n : ℕ) : Prop :=
  ∀ i : I, ∃ v : Fin n → A, ∀ g : G, (∀ j, g • v j = v j) → g • i = i

variable {G A I} {H : Type*} [MulAction G H] {n m : ℕ}

theorem Marked.prod (h : Marked G A I n) (k : Marked G A H m) :
    Marked G A (I × H) (n+m) := by
  rintro ⟨i,j⟩
  obtain ⟨u,hu⟩ := h i
  obtain ⟨v,hv⟩ := k j
  refine ⟨Fin.append u v,fun g hg => Prod.ext (hu g ?_) (hv g ?_)⟩
  · intro a
    simpa only [Fin.append_left] using hg (Fin.castAdd m a)
  intro b
  simpa only [Fin.append_right] using hg (Fin.natAdd n b)

theorem Marked.pad [Nonempty A] (h : Marked G A I n) (hle : n ≤ m) :
    Marked G A I m := by
  intro i
  obtain ⟨v,hv⟩ := h i
  obtain ⟨a⟩ := ‹Nonempty A›
  let f := Fin.castLE hle
  let w := Function.extend f v (fun _ => a)
  refine ⟨w,fun g hg => hv g (fun j => ?_)⟩
  have eq : w (f j) = v j := (Fin.castLE_injective hle).extend_apply v _ j
  simpa only [eq] using hg (f j)

theorem Marked.combined (h : Marked G A I n) (k : Marked G A H m) :
    Marked G A (Four I × Twice H) (4*n + 2*m) := by
  rw [show 4*n + 2*m = (n+n+(n+n))+(m+m) by omega]
  exact ((h.prod h).prod (h.prod h)).prod (k.prod k)

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V] (ρ : G →* (V ≃ₗ[E] V))

def fixedSpan (I : Type*) [MulAction G I] : Submodule E (Dual E V) :=
  span E {f | ∃ i : I, f ∈ fixed ρ (fun g j => g • j) i}

theorem Marked.transfer (h : Marked G A I n) :
    fixedSpan ρ I ≤ fixedSpan ρ (Fin n → A) := by
  apply Submodule.span_mono
  rintro f ⟨i,hi⟩
  obtain ⟨v,hv⟩ := h i
  exact ⟨v,fun g hg => hi g (hv g (fun j => congrFun hg j))⟩

end GI.LogSquared.Classical.Twist.Data
