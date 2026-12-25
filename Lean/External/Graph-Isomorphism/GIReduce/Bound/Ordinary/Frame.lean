module

public import GIReduce.Bound.Cut.Local

@[expose] public section

/-!
# Initial ordinary tasks

A cover acts on local points and on an auxiliary set for the top.
The kernel of the latter action is allowed to be smaller than the
kernel of the specified quotient. Kernel projections are read in the
denoted group, with explicit lifts to the cover. The lifts need not be
homomorphisms before quotienting out the denominator.
-/

namespace GI.Faithful.Ordinary

variable {d : ℕ}

structure Frame (j : Internal d) where
  kernel : Subgroup j.cover.group
  normal : kernel.Normal
  full : j.cover.denominator ≤ kernel
  generators : List j.cover.group
  generated : listGroup generators = kernel
  short : generators.length ≤ j.measure^2
  degree : ℕ
  degree_le : degree ≤ j.degree
  top : j.cover.group →* Equiv.Perm (Fin degree)
  via : top.ker ≤ kernel
  m : ℕ
  count : m ≤ j.degree + 1
  owner : Fin j.degree → Fin m
  slots : j.cover.group →* Equiv.Perm (Fin m)
  equivariant : ∀ g y, owner (g.val y) = slots g (owner y)
  trivial : kernel ≤ slots.ker
  factor : Fin m → kernel →* j.cover.denote
  lift : Fin m → kernel → kernel
  value : ∀ a k, j.cover.project (lift a k).val = factor a k
  same : ∀ a k, factor a (lift a k) = factor a k
  different : ∀ a b, a ≠ b → ∀ k, factor b (lift a k) = 1
  separate : ∀ k, (∀ a, factor a k = 1) ↔ j.cover.project k.val = 1
  conjugate : ∀ g : j.cover.group, ∀ k l : kernel, l.val = g*k.val*g⁻¹ → ∀ a,
    factor (slots g a) l = j.cover.project g * factor a k * (j.cover.project g)⁻¹
  pointwise : ∀ a k, (∀ y, owner y = a → k.val.val y = y) → factor a k = 1

attribute [instance] Frame.normal

namespace Frame

open GI.Service

variable {j : Internal d} (F : Frame j)

abbrev Part (a : Fin F.m) := (F.factor a).range

noncomputable def topLog := Nat.clog 2 (Nat.card (j.cover.group ⧸ F.kernel))

noncomputable def localLog (a : Fin F.m) := Nat.clog 2 (Nat.card (F.Part a))

noncomputable def maxLog := Finset.univ.sup F.localLog

theorem local_le (a : Fin F.m) : F.localLog a ≤ F.maxLog :=
  Finset.le_sup (f := F.localLog) (Finset.mem_univ _)

def roots := fullList F.kernel F.generators F.generated

def partGens (a : Fin F.m) := F.roots.map (F.factor a)

theorem roots_generated : listGroup F.roots = ⊤ := fullList_eq _ _ _

theorem part_generated (a : Fin F.m) : listGroup (F.partGens a) = F.Part a := by
  rw [partGens, listGroup_map, F.roots_generated,Subgroup.map_top]

theorem part_length (a : Fin F.m) : (F.partGens a).length ≤ j.measure^2 := by
  rw [partGens,List.length_map,roots,fullList,liftList_length]
  exact F.short

def coverGens (a : Fin F.m) := F.roots.map fun k => (F.lift a k).val

theorem coverGens_length (a : Fin F.m) : (F.coverGens a).length ≤ j.measure^2 := by
  rw [coverGens,List.length_map,roots,fullList,liftList_length]
  exact F.short

theorem coverGens_spec (a : Fin F.m) :
    listGroup ((F.coverGens a).map j.cover.project) = F.Part a := by
  rw [← F.part_generated,coverGens,List.map_map,partGens]
  exact congrArg listGroup (List.map_congr_left fun k _ => F.value a k)

theorem conjugate_part (g : j.cover.group) (a : Fin F.m) {y : j.cover.denote}
    (hy : y ∈ F.Part a) :
    j.cover.project g * y * (j.cover.project g)⁻¹ ∈ F.Part (F.slots g a) := by
  obtain ⟨k,rfl⟩ := hy
  exact ⟨MulAut.conjNormal g k,F.conjugate g k _ (MulAut.conjNormal_apply _ _) a⟩

end Frame
end GI.Faithful.Ordinary
