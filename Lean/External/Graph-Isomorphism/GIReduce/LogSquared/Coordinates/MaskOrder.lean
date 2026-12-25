module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Mask

@[expose] public section

/-! # Split the existing binary mask order by the next zero or one -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Coordinates.Decompose.Effective
namespace Ranks
variable {X : Type} [DecidableEq X]

def masks : List X → List (Finset X)
  | [] => [∅]
  | x :: xs => masks xs ++ (masks xs).map (insert x)

def choose (xs : List X) (t : ℕ) := (masks xs).filter fun B => B.card == t

private def support (xs : List X) (f : X → Fin 2) := xs.toFinset.filter (fun x => f x = 1)

private theorem other {x : X} {xs : List X} (hx : x ∉ xs) (f : X → Fin 2) :
    support (x :: xs) (Function.update f x 0) = support xs f ∧
    support (x :: xs) (Function.update f x 1) = insert x (support xs f) := by
  constructor <;> ext y <;> by_cases h : y = x
  all_goals first | subst y; simp [support,hx] | simp [support,h]

private theorem order (xs : List X) (h : xs.Nodup) :
    (indices (fun _ : X => 2) xs).map (support xs) = masks xs := by
  induction xs with
  | nil => simp [indices,support,masks]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    rw [masks,← ih ht,indices]
    have htwo : List.finRange 2 = [0,1] := by decide
    simp only [htwo,List.product_cons,List.nil_product,List.append_nil,
      List.map_map,List.map_append,Function.comp_def]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun f _ => (other hx f).1)
      (List.map_congr_left fun f _ => (other hx f).2)

theorem actual (n t : ℕ) : choose (List.finRange n) t = Binary.selected n t := by
  have he : support (List.finRange n) = Binary.subset n := by
    funext f
    ext x
    simp [support,Binary.subset]
  rw [choose,← order _ (List.nodup_finRange _),he]
  rfl

end Ranks

end GI.LogSquared.Coordinates.Native
end
