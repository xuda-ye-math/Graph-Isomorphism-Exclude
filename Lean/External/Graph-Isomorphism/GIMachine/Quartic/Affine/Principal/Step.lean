module

public import GIMachine.Quartic.Affine.Principal.Cursor
public import GIMachine.Quartic.Affine.Principal.Scalar
public import GIMachine.Quartic.Affine.Descent.View
public import GIMachine.First.Atom.Grow.Closure

@[expose] public section

/-!
# The lower endpoint of the next scan

One permutation list suffices for the state. Normality, inclusion and
the scalar test are maintained by the cursor invariant. Its public
size bound is independent of the scan counter.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine

section Bound

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (M : GI.Vector.Affine.Frame.{0,0,0} p P d)
    (u : M.G →* Perm m) (v : Descent.View M u)

include v in
theorem endpoint_bound (K : M.NormalNode) :
    ((Codec.permutation m).list.put (K.gens.map u)).length ≤ Image.capacity m := by
  have h : (K.gens.map u).length ≤ m*m := by
    rw [List.length_map,← pow_two]
    exact K.short.trans_eq (congrArg (· ^ 2) v.size)
  apply ((Codec.permutation m).list_length_le _ ((m+1)*(m+1)) (fun g _ => ?_)).trans
  · exact Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h)
  · rw [← pow_two]
    exact GI.Tables.Size.permutation le_rfl g

end Bound

namespace Cursor

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (ev : Evaluates) (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (K : ∀ a, (M a).NormalNode) (hk : ∀ a, ¬ (K a).group ≤ (M a).Scalars)
    (c : ∀ a, Cursor (M a) (K a))

include ev h v in
theorem move
    (hl : PermList Γ (fun a => (c a).lower.gens.map (u a)))
    (hu : PermList Γ (fun a => (head (K a) (hk a) (c a)).val.upper.gens.map (u a))) :
    PermList Γ (fun a => (next (K a) (hk a) (c a)).lower.gens.map (u a)) := by
  let g := fun a => (head (K a) (hk a) (c a)).val.upper.gens
  have ht := scalar_num ev h (fun a => (v a).faithful) g hu
  apply Word.congr (Atom.Grow.test (p := fun a => (M a).adjointFrame.linearTest (g a)) hu hl ht)
  intro a
  unfold next
  dsimp only [g]
  split <;> simp_all only

end Cursor
end GI.RAM.First.Quartic.Inflation.Affine.Principal
