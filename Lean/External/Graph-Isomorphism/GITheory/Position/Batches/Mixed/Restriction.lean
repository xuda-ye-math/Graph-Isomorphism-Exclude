module

public import GITheory.Position.Batches.Positions
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

/-!
# Cutting a wreath element along an invariant subset

Restriction is extended by the identity on the other positions.
Multiplication in the wreath product uses the inverse outer permutation
for its base coordinates. Invariance ensures that this inverse does
not cross the cut.
-/

namespace GI.Position.Batches.Mixed

open Equiv

variable {G X H : Type*} [Group G] [Group H] [DecidableEq X]

def Stable (π : Perm X) (B : Finset X) : Prop := ∀ i, π i ∈ B ↔ i ∈ B

variable {π : Perm X} {B C : Finset X}

omit [DecidableEq X] in
theorem Stable.inv (h : Stable π B) : Stable π⁻¹ B := by
  intro i
  simpa using (h (π⁻¹ i)).symm

theorem Stable.inter (h : Stable π B) (k : Stable π C) : Stable π (B ∩ C) :=
  fun i => by rw [Finset.mem_inter,Finset.mem_inter,h i,k i]

theorem Stable.compl [Fintype X] (h : Stable π B) : Stable π Bᶜ :=
  fun i => by rw [Finset.mem_compl,Finset.mem_compl,h i]

def mask (π : Perm X) (B : Finset X) (h : Stable π B) : Perm X :=
  Perm.ofSubtype (p := fun i => i ∈ B) (π.subtypePerm h)

theorem mask_in (h : Stable π B) {i : X} (hi : i ∈ B) : mask π B h i = π i :=
  Perm.ofSubtype_subtypePerm_of_mem _ hi

theorem mask_out (h : Stable π B) {i : X} (hi : i ∉ B) : mask π B h i = i :=
  Perm.ofSubtype_apply_of_not_mem _ hi

theorem mask_stable (h : Stable π B) (k : Stable π C) : Stable (mask π B h) C := by
  intro i
  by_cases hi : i ∈ B
  · rw [mask_in _ hi,k i]
  · rw [mask_out _ hi]

theorem mask_inter (h : Stable π B) (k : Stable π C) :
    mask (mask π B h) C (mask_stable h k) = mask π (B ∩ C) (h.inter k) := by
  ext i
  by_cases hi : i ∈ C
  · rw [mask_in _ hi]
    by_cases h' : i ∈ B
    · rw [mask_in _ h',mask_in _ (Finset.mem_inter.mpr ⟨h',hi⟩)]
    · rw [mask_out _ h',mask_out _ (fun e => h' (Finset.mem_inter.mp e).1)]
  · rw [mask_out _ hi,mask_out _ (fun e => hi (Finset.mem_inter.mp e).2)]

def restrictPerm (f : H →* Perm X) (B : Finset X) (h : ∀ g, Stable (f g) B) :
    H →* Perm B where
  toFun g := (f g).subtypePerm (h g)
  map_one' := by
    ext i
    change f 1 i.val = i.val
    rw [map_one]
    rfl
  map_mul' g k := by
    ext i
    change f (g*k) i.val = f g (f k i.val)
    rw [map_mul,Perm.mul_apply]

def maskHom (f : H →* Perm X) (B : Finset X) (h : ∀ g, Stable (f g) B) :
    H →* Perm X :=
  (Perm.ofSubtype (p := fun i => i ∈ B)).comp (restrictPerm f B h)

theorem maskHom_apply (f : H →* Perm X) (B : Finset X) (h : ∀ g, Stable (f g) B)
    (g : H) : maskHom f B h g = mask (f g) B (h g) := rfl

def clip (p : Wreath G X) (B : Finset X) (h : Stable p.outer B) : Wreath G X :=
  ⟨fun i => if i ∈ B then p.base i else 1,mask p.outer B h⟩

variable {p : Wreath G X}

theorem clip_in (h : Stable p.outer B) {i : X} (hi : i ∈ B) :
    (clip p B h).outer i = p.outer i ∧ (clip p B h).base i = p.base i :=
  ⟨mask_in _ hi,ite_eq_left hi⟩

theorem clip_out (h : Stable p.outer B) {i : X} (hi : i ∉ B) :
    (clip p B h).outer i = i ∧ (clip p B h).base i = 1 :=
  ⟨mask_out _ hi,ite_eq_right hi⟩

theorem clip_product [Fintype X] (h : Stable p.outer B) :
    clip p Bᶜ h.compl * clip p B h = p := by
  apply Wreath.ext
  · funext i
    rw [Wreath.mul_base]
    by_cases hi : i ∈ B
    · obtain ⟨he,hb⟩ := clip_out h.compl (i := i) (by simpa using hi)
      rw [Equiv.Perm.inv_eq_iff_eq.mpr he.symm,hb,one_mul,(clip_in h hi).2]
    · have ho : Stable (clip p Bᶜ h.compl).outer B := mask_stable h.compl h
      have hi' : (clip p Bᶜ h.compl).outer⁻¹ i ∉ B := mt (ho.inv i).mp hi
      rw [(clip_out h hi').2,mul_one,(clip_in h.compl (Finset.mem_compl.mpr hi)).2]
  · ext i
    rw [Wreath.mul_outer,Perm.mul_apply]
    by_cases hi : i ∈ B
    · rw [(clip_in h hi).1,(clip_out h.compl (i := p.outer i)
        (by simpa using (h i).mpr hi)).1]
    · rw [(clip_out h hi).1,(clip_in h.compl (Finset.mem_compl.mpr hi)).1]

end GI.Position.Batches.Mixed
