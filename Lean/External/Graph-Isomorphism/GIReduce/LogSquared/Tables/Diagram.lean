module

public import GIReduce.LogSquared.Tables.Parts

@[expose] public section

/-!
# Three orbit lists at a level of the permuted product

The left and right links merely forget a mark. The middle link
coarsens the orbit partition with the mark fixed. This identifies
exactly the constraints checked by every source tag.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} {τ : RightAction G (Fin k)}

namespace Parts
variable (F : Parts τ) (ρ : RightAction G (Fin n))

def nodes (j : ℕ) : Bundle ρ (Name k j) where
  action := nameAction τ j
  keys := names k j
  all := names_all
  part I := F.part I.val
  gens I := F.generators I.val
  generated _ := rfl
  conjugate I := F.transport I.val

def edges (j : ℕ) : Bundle ρ (Mark k j) where
  action := markAction τ j
  keys := marks k j
  all := marks_all
  part z := F.part (lower z).val
  gens z := F.generators (lower z).val
  generated _ := rfl
  conjugate z g h hh := by
    rw [lower_move]
    exact F.transport _ g h hh

def tags (j : ℕ) : Bundle ρ (Mark k j) where
  action := markAction τ j
  keys := marks k j
  all := marks_all
  part z := F.part (upper z).val
  gens z := F.generators (upper z).val
  generated _ := rfl
  conjugate z := F.transport (upper z).val

def down (hj : j < k) : (F.edges ρ j).Link (F.nodes ρ j) where
  key := lower
  onto := lower_onto hj
  respects := lower_move τ
  inside _ := le_rfl

def middle (j : ℕ) : (F.edges ρ j).Link (F.tags ρ j) where
  key := id
  onto := Function.surjective_id
  respects _ _ := rfl
  inside _ := F.mono (Finset.erase_subset _ _)

def lift (j : ℕ) : (F.tags ρ j).Link (F.nodes ρ (j+1)) where
  key := upper
  onto := upper_onto
  respects _ _ := rfl
  inside _ := le_rfl

theorem coverage (hj : j < k) :
    FiberCover ((F.nodes ρ j).rows ∘ (F.down ρ hj).layer.parent)
      ((F.nodes ρ (j+1)).rows ∘ (F.lift ρ j).layer.parent) (F.middle ρ j).layer := by
  have h₁ := funext ((F.down ρ hj).rows_same (fun _ => rfl))
  have h₂ := funext ((F.lift ρ j).rows_same (fun _ => rfl))
  unfold Function.comp
  rw [h₁,h₂]
  exact (F.middle ρ j).cover

theorem edge_kernel (j : ℕ) (J : Subgroup G) (ht : J ≤ τ.toPerm.ker)
    (hr : J ≤ ρ.toPerm.ker) : J ≤ (F.edges ρ j).tableAction.toPerm.ker :=
  (F.edges ρ j).fixes J (mark_fixed τ J ht j) hr

theorem edge_bound (j : ℕ) (hk : 2^k ≤ n) :
    (F.edges ρ j).codes.length ≤ (n+2)^3 := by
  have h : k ≤ n := (Nat.lt_two_pow_self (n := k)).le.trans hk
  have hn := Nat.le_add_right n 2
  refine (F.edges ρ j).count.trans ?_
  rw [pow_succ,pow_two]
  exact Nat.mul_le_mul ((marks_bound k j).trans
    (Nat.mul_le_mul (hk.trans hn) (h.trans hn))) hn

end Parts
end Flags
end GI.LogSquared.Star
