module

public import GIE.Nested.Induced

@[expose] public section

/-! # The second comparison has the same fibers as the original record test -/

noncomputable section
namespace GIE.Nested

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted

variable {u c : ℕ}

theorem move_mono {A B : Family (Fin u)} (h : A ⊆ B) (g : Perm (Fin u)) :
    move A g ⊆ move B g := Finset.map_subset_map.mpr h

def encode (A : Support u) (r : Perm (Fin c)) (g : Perm (Fin u)) (x : Key c u) :=
  blocks (push r x.1) (mask A (move x.2 g⁻¹))

theorem separate (A : Support u) (r : Perm (Fin c)) (g : Perm (Fin u)) (x y : Key c u)
    (hx : move x.2 g⁻¹ ⊆ A.family) (hy : move y.2 g⁻¹ ⊆ A.family)
    (e : encode A r g x = encode A r g y) : x = y := by
  obtain ⟨p,q⟩ := blocks_eq.mp e
  refine Prod.ext ?_ ((act g⁻¹).injective (mask_eq A hx hy q))
  exact (send r).symm.injective p

variable {H : Type} [Group H] (X Y : Data c u)
    (ρ : H →* Perm (Fin u)) (μ : H →* Perm (Fin c))
    (h : ∀ a, move (union X).family (ρ a) = (union X).family)
    (r : Perm (Fin c)) (g : Perm (Fin u))

theorem encode_change (a : H) (x : Key c u) :
    send (combine (μ a) (induced (union X) ρ h a)) (encode (union X) 1 1 x) =
      encode (union X) r g (change (μ a * r) (ρ a * g) x) := by
  change push (combine _ _)⁻¹ _ =
    blocks (push r (push (μ a * r)⁻¹ x.1)) (mask (union X) (move (move x.2 (ρ a * g)) g⁻¹))
  rw [encode,inv_one,push_one,move_one,combine_inv,blocks_push,mask_move,
    mul_inv_rev, push_mul,push_cancel,← move_mul,mul_inv_cancel_right]

theorem compare (old : move (union X).family g = (union Y).family) (a : H) :
    carries ((content X).map (Weighted.map (encode (union X) 1 1)))
      ((content Y).map (Weighted.map (encode (union X) r g)))
      (send (combine (μ a) (induced (union X) ρ h a))) ↔
    carries (content X) (content Y) (change (μ a * r) (ρ a * g)) := by
  refine recode _ _ _ _ _ _ (fun x => move x.2 g⁻¹ ⊆ (union X).family) ?_ ?_
    (separate _ _ _) (encode_change X ρ μ h r g a)
  · intro x hx w
    change move (move x.key.2 (ρ a * g)) g⁻¹ ⊆ _
    rw [← move_mul,mul_inv_cancel_right]
    exact (move_mono (supported X x hx w) (ρ a)).trans (h a).subset
  · intro y hy w
    have b := move_mono (supported Y y hy w) g⁻¹
    rwa [← old,← move_mul,mul_inv_cancel,move_one] at b

end GIE.Nested
