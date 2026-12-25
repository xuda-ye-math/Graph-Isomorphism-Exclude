module

public import GIMachine.First.Quartic.Restriction.Matrix
public import GIMachine.First.Atom.Pointwise.Select
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Testing equality of two right cosets

Only the faithful permutation images are needed to evaluate the tests.
-/

namespace GI.RAM.First.Quartic.Restriction

open GI.Tables GI.Tables.Label
open GI.Faithful (Numbered Perm)

open Formula

variable {α : Type} {Γ : Context α} {H I J : α → Type} [∀ a, Group (H a)]
    {d p : α → ℕ} {R : ∀ a, Numbered (d a) (p a) (H a)}
    {L : ∀ a, Side (H a) (I a)} {B : ∀ a, Side (H a) (J a)}
    {c : ∀ a, Grid (H a) (I a) (J a)}

variable {N : ∀ a, Subgroup (H a)} {n : ∀ a, Name (N a)}

theorem same_num (hp : Num Γ p) (hn : Word Γ (fun a => perms (R a) (n a).gens))
    {x y : ∀ a, H a} (hx : Scan.Table Γ (fun a => (R a).action (x a)))
    (hy : Scan.Table Γ (fun a => (R a).action (y a))) :
    Num Γ (fun a => Image.bit (Same (N a) (x a) (y a))) := by
  have h : Image.PermList Γ (fun a => (n a).gens.map (R a).action) := hn
  apply (h.member (hx.mul (hy.inv hp) hp) hp).congr
  intro a
  rw [listGroup_map, (n a).generated, ← map_inv, ← map_mul,
    Subgroup.mem_map_iff_mem (R a).injective]
  rfl

theorem test_num [∀ a, DecidablePred (· ∈ N a)]
    (hp : Num Γ p) (hn : Word Γ (fun a => perms (R a) (n a).gens))
    {x y : ∀ a, I a} (hx : Scan.Table Γ (fun a => (R a).action ((L a).label (x a))))
    (hy : Scan.Table Γ (fun a => (R a).action ((L a).label (y a)))) :
    Num Γ (fun a => if (L a).test (N a) (x a) (y a) then 1 else 0) := by
  apply (same_num (R := R) (n := n) (x := fun a => (L a).label (x a))
    (y := fun a => (L a).label (y a)) hp hn hx hy).congr
  intro a
  rw [← (L a).test_iff (N a)]
  split
  · exact Image.bit_true ‹_›
  · exact Image.bit_false ‹_›

end GI.RAM.First.Quartic.Restriction
