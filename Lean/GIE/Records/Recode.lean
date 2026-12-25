module

public import GIE.Records.Mass

@[expose] public section

/-! # It suffices to encode the keys which actually carry mass -/

noncomputable section
namespace GIE.Records

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv

namespace Weighted

variable {X Y Z : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def Supported (L : List (Weighted X)) (P : X → Prop) :=
  ∀ a ∈ L, a.weight ≠ 0 → P a.key

theorem at_point (L : List (Weighted X)) (f : X → Y) {P : X → Prop} (h : Supported L P)
    (inj : ∀ x y, P x → P y → f x = f y → x = y) (c : Bits) {x : X} (hx : P x) :
    mass (L.map (map f)) c (f x) = mass L c x := by
  unfold mass
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  by_cases hw : a.weight = 0
  · simp [contribution,map,hw]
  have eq : f a.key = f x ↔ a.key = x :=
    ⟨inj _ _ (h a ha hw) hx,congrArg _⟩
  simp only [Function.comp_apply,contribution,map,eq]

theorem away (L : List (Weighted X)) {P : X → Prop} (h : Supported L P) {x : X}
    (c : Bits) (hx : ¬ P x) : mass L c x = 0 := by
  by_contra ne
  obtain ⟨a,ha,_,rfl,hw⟩ := witness ne
  exact hx (h a ha hw)

omit [DecidableEq X] in
theorem image_away (L : List (Weighted X)) (f : X → Y) {P : X → Prop} (h : Supported L P)
    (c : Bits) {y : Y} (hy : ¬ ∃ x, P x ∧ f x = y) :
    mass (L.map (map f)) c y = 0 := by
  by_contra ne
  obtain ⟨b,hb,_,e,hw⟩ := witness ne
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact hy ⟨_,h a ha hw,e⟩

theorem recode (L : List (Weighted X)) (R : List (Weighted Y)) (a : X → Z) (b : Y → Z)
    (f : X ≃ Y) (g : Z ≃ Z) (P : Y → Prop)
    (hl : Supported L (fun x => P (f x))) (hr : Supported R P)
    (inj : ∀ x y, P x → P y → b x = b y → x = y) (comm : ∀ x, g (a x) = b (f x)) :
    carries (L.map (map a)) (R.map (map b)) g ↔ carries L R f := by
  have ia : ∀ x y, P (f x) → P (f y) → a x = a y → x = y := fun x y hx hy e =>
    f.injective (inj _ _ hx hy (by rw [← comm,← comm,e]))
  have comp (c : Bits) (x : X) (h : P (f x)) :
      mass (L.map (map a)) c (a x) = mass (R.map (map b)) c (g (a x)) ↔
      mass L c x = mass R c (f x) := by
    rw [comm,at_point L a hl ia c h,at_point R b hr inj c h]
  constructor
  · intro t c x
    by_cases hx : P (f x)
    · exact (comp c x hx).mp (t c (a x))
    · rw [away L hl c (x := x) hx,away R hr c hx]
  · intro t c z
    by_cases h : ∃ x, P (f x) ∧ a x = z
    · obtain ⟨x,hx,rfl⟩ := h
      exact (comp c x hx).mpr (t c x)
    · rw [image_away L a hl c h,image_away R b hr c]
      rintro ⟨y,hy,e⟩
      exact h ⟨f.symm y,by simpa, g.injective (by rw [comm,apply_symm_apply,e])⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem map_map (L : List (Weighted X)) (f : X → Y) (g : Y → Z) :
    (L.map (map f)).map (map g) = L.map (map (g ∘ f)) := by
  rw [List.map_map]
  rfl

end Weighted

end GIE.Records
