module

public import GITheory.Table.Subset.Basic
public import GITheory.Group.Coset
public import Mathlib.GroupTheory.Index

@[expose] public section

/-!
# Comparing one orbit before and after a restriction

The cardinal estimate uses the change in the size of a homomorphic
image. An orbit may be large at a single step, while the product of
all such changes along a descending chain telescopes.
-/

noncomputable section

namespace GI.Selection

variable {G H X : Type*} [Group G] [Group H] (ρ : RightAction G X) (K J : Subgroup G) (x : X)

def images : Set X := Set.range fun g : K => ρ.act x g.val

theorem mem_images (y : X) : y ∈ images ρ K x ↔ ∃ g ∈ K, ρ.act x g = y := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,g.property,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨⟨g,hg⟩,rfl⟩

theorem images_of_mem {y : X} (hy : y ∈ images ρ K x) :
    images ρ K y = images ρ K x := by
  obtain ⟨g,hg,rfl⟩ := (mem_images _ _ _ _).mp hy
  ext z
  rw [mem_images,mem_images]
  constructor
  · rintro ⟨h,hh,rfl⟩
    exact ⟨_,K.mul_mem hg hh,ρ.act_mul _ _ _⟩
  · rintro ⟨h,hh,rfl⟩
    exact ⟨_,K.mul_mem (K.inv_mem hg) hh,by rw [← ρ.act_mul,mul_inv_cancel_left]⟩

def volume := Nat.card (images ρ K x)

variable [Finite G]

instance finiteImages : Finite (images ρ K x) := by
  unfold images
  exact Set.finite_range _ |>.to_subtype

theorem volume_pos : 0 < volume ρ K x := by
  let : Nonempty (images ρ K x) := ⟨⟨_,1,rfl⟩⟩
  exact Nat.card_pos

theorem volume_shrink [Finite H] (h : J ≤ K) (φ : G →* H)
    (he : ∀ u ∈ K, ∀ v ∈ K, φ u = φ v → ρ.act x u = ρ.act x v) :
    volume ρ K x * Nat.card (J.map φ) ≤ volume ρ J x * Nat.card (K.map φ) := by
  choose g hg hmove using fun z : images ρ K x => (mem_images _ _ _ _).mp z.property
  choose a ha himg using fun z : J.map φ => z.property
  let f : images ρ K x × J.map φ → images ρ J x × K.map φ := fun z =>
    (⟨_,(mem_images _ _ _ _).mpr ⟨_,ha z.2,rfl⟩⟩,
      ⟨_,⟨_,K.mul_mem (K.inv_mem (h (ha z.2))) (hg z.1),rfl⟩⟩)
  have hf : Function.Injective f := by
    rintro ⟨u,i⟩ ⟨v,j⟩ e
    have he₁ : ρ.act x (a i) = ρ.act x (a j) := congrArg (fun z => z.1.val) e
    have he₂ : φ ((a i)⁻¹*g u) = φ ((a j)⁻¹*g v) := congrArg (fun z => z.2.val) e
    have he₃ : φ (g u) = φ (a i*((a j)⁻¹*g v)) := by
      rw [map_mul,← he₂,← map_mul,mul_inv_cancel_left]
    have huv := he _ (hg u) _ (K.mul_mem (h (ha i)) (K.mul_mem (K.inv_mem (h (ha j))) (hg v))) he₃
    rw [ρ.act_mul x (a i),he₁,← ρ.act_mul,mul_inv_cancel_left,hmove,hmove] at huv
    obtain rfl := Subtype.ext huv
    rw [map_mul,map_mul,mul_right_cancel_iff,map_inv,map_inv,inv_inj,himg,himg] at he₂
    rw [show i = j from Subtype.ext he₂]
  simpa only [volume,Nat.card_prod] using Nat.card_le_card_of_injective f hf

end GI.Selection
