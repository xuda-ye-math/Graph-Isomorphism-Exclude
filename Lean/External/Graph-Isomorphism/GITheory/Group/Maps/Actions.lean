module

public import GITheory.Group.Maps
public import GITheory.Group.Sift.Transport

@[expose] public section

/-!
# Computing the kernel of an auxiliary action

Adjoin the auxiliary permutation domain to the cover domain. Place its
points first in the base. The verified pointwise stabilizer procedure
then returns precisely the kernel in the supplied subgroup.
-/

namespace GI.RightAction

variable {G H X Y : Type*} [Group G] [Group H] (ρ : RightAction G X) (σ : RightAction G Y)

/-- Action on two disjoint domains with the same acting element. -/
def sum : RightAction G (X ⊕ Y) where
  act p g := Sum.map (fun x => ρ.act x g) (fun y => σ.act y g) p
  act_one p := by cases p <;> simp
  act_mul p g h := by cases p <;> simp [act_mul]

@[simp] theorem sum_inl (x : X) (g : G) :
    (ρ.sum σ).act (.inl x) g = .inl (ρ.act x g) := rfl

@[simp] theorem sum_inr (y : Y) (g : G) :
    (ρ.sum σ).act (.inr y) g = .inr (σ.act y g) := rfl

theorem ker_iff_fixed (g : G) : g ∈ ρ.toPerm.ker ↔ ∀ x, ρ.act x g = x := by
  rw [MonoidHom.mem_ker, ← inv_inj, inv_one, Equiv.Perm.ext_iff]
  simp only [inv_toPerm_apply, Equiv.Perm.one_apply]

theorem eq_of_act_eq (hf : Function.Injective ρ.toPerm) {g h : G}
    (he : ∀ x, ρ.act x g = ρ.act x h) : g = h := by
  apply hf
  rw [← inv_inj]
  ext x
  rw [inv_toPerm_apply, inv_toPerm_apply, he]

theorem sum_base (xs : List X) (ys : List Y) (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    (hf : ∀ g, (∀ x, ρ.act x g = x) → (∀ y, σ.act y g = y) → g = 1) (K : Subgroup G) :
    Sift.IsBase (ρ.sum σ) (ys.map Sum.inr ++ xs.map Sum.inl) K := by
  intro g _ hg
  rw [List.forall_mem_append, List.forall_mem_map, List.forall_mem_map] at hg
  exact hf g (fun x => Sum.inl.inj (hg.2 x (hx x))) (fun y => Sum.inr.inj (hg.1 y (hy y)))

theorem sum_base_of_faithful (xs : List X) (ys : List Y) (hx : ∀ x, x ∈ xs)
    (hf : Function.Injective ρ.toPerm) (K : Subgroup G) :
    Sift.IsBase (ρ.sum σ) (ys.map Sum.inr ++ xs.map Sum.inl) K := by
  intro g _ hg
  rw [List.forall_mem_append, List.forall_mem_map, List.forall_mem_map] at hg
  exact ρ.eq_of_act_eq hf fun x => (Sum.inl.inj (hg.2 x (hx x))).trans (ρ.act_one x).symm

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (xs : List X) (ys : List Y) (s : List G)

/-- The second action may have a kernel. No group enumeration is used. -/
def kernelList : List G :=
  Sift.fastPointwise (ρ.sum σ) (ys.map Sum.inr) (xs.map Sum.inl) s

theorem kernelList_correct (hy : ∀ y, y ∈ ys)
    (hb : Sift.IsBase (ρ.sum σ) (ys.map Sum.inr ++ xs.map Sum.inl) (listGroup s)) :
    listGroup (ρ.kernelList σ xs ys s) = listGroup s ⊓ σ.toPerm.ker := by
  ext g
  rw [kernelList, Sift.fastPointwise_correct _ _ _ hb, Subgroup.mem_inf, σ.ker_iff_fixed,
    List.forall_mem_map]
  exact and_congr_right fun _ => ⟨fun h y => Sum.inr.inj (h y (hy y)),
    fun h y _ => congrArg Sum.inr (h y)⟩

theorem kernelList_length
    (hb : Sift.IsBase (ρ.sum σ) (ys.map Sum.inr ++ xs.map Sum.inl) (listGroup s)) :
    (ρ.kernelList σ xs ys s).length ≤
      s.length + (ys.length + xs.length) * (Fintype.card X + Fintype.card Y) := by
  simpa only [kernelList, List.length_map, Fintype.card_sum] using
    Sift.fastPointwise_length (ρ.sum σ) (ys.map Sum.inr) (xs.map Sum.inl) hb

end GI.RightAction
