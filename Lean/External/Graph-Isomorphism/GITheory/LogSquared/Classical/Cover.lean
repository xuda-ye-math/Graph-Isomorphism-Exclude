module

public import GITheory.LogSquared.Classical.Parabolic

@[expose] public section

/-!
# Counting images under a representation

A finite cover is allowed to repeat images and to contain extra
vectors. Multiplying its size by the number of cosets is safe even
if the images of the cosets overlap.
-/

namespace GI.LogSquared.Classical.Natural

variable {A B D V W : Type*} {m n : ℕ}

def Covered (f : A → V) (n : ℕ) : Prop :=
  ∃ s : Finset V, s.card ≤ n ∧ ∀ a, f a ∈ s

namespace Covered

theorem mono {f : A → V} (h : Covered f m) (hle : m ≤ n) : Covered f n := by
  obtain ⟨s,hs,hf⟩ := h
  exact ⟨s,hs.trans hle,hf⟩

theorem singleton {f : A → V} (x : V) (h : ∀ a, f a = x) : Covered f 1 := by
  classical
  exact ⟨{x},by simp,fun a => by simp [h a]⟩

theorem all [Fintype A] (f : A → V) : Covered f (Fintype.card A) := by
  classical
  exact ⟨Finset.univ.image f,Finset.card_image_le.trans (by simp),
    fun a => Finset.mem_image_of_mem f (Finset.mem_univ a)⟩

theorem pull {f : A → V} {g : B → W} (h : Covered f n) (T : V → W)
    (he : ∀ b, ∃ a, g b = T (f a)) : Covered g n := by
  classical
  obtain ⟨s,hs,hf⟩ := h
  refine ⟨s.image T,Finset.card_image_le.trans hs,fun b => ?_⟩
  obtain ⟨a,ha⟩ := he b
  exact Finset.mem_image.mpr ⟨f a,hf a,ha.symm⟩

theorem branch [Fintype D] {f : A → V} {g : B → W} (h : Covered f n) (T : D → V → W)
    (he : ∀ b, ∃ d a, g b = T d (f a)) : Covered g (Fintype.card D * n) := by
  classical
  obtain ⟨s,hs,hf⟩ := h
  refine ⟨(Finset.univ ×ˢ s).image (Function.uncurry T),Finset.card_image_le.trans ?_,fun b => ?_⟩
  · rw [Finset.card_product,Finset.card_univ]
    exact Nat.mul_le_mul_left _ hs
  obtain ⟨d,a,ha⟩ := he b
  exact Finset.mem_image.mpr ⟨(d,f a),Finset.mem_product.mpr ⟨Finset.mem_univ _,hf a⟩,ha.symm⟩

end Covered

open Matrix
variable {ι F K : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [Field K] [AddCommGroup V] [Module K V]

def images (ρ : SpecialLinearGroup ι F →* (V ≃ₗ[K] V)) (x : V)
    (a : SpecialLinearGroup ι F) : V := ρ a x

def Pair.images (P : Pair ι F K V) (x : V) (g : (ι → F) × SpecialLinearGroup ι F) : V :=
  act P.translation g.1 (P.linear g.2 x)

theorem covered_block (ρ : SpecialLinearGroup (Unit ⊕ ι) F →* (V ≃ₗ[K] V)) (x : V)
    (v : ι → F) (a : SpecialLinearGroup ι F) :
    ρ (block v a) x = (Pair.ofFull ρ).images x (v,a) := by
  rw [factor,map_mul]
  rfl

end GI.LogSquared.Classical.Natural
