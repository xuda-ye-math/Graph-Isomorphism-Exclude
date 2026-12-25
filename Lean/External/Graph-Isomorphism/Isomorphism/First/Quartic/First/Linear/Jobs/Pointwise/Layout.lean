module

public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Frame
public import Isomorphism.First.Alternative.Register.Frame

@[expose] public section

/-!
# From a coordinate mask to the ordinary lift invariant

A chart owns two kinds of positions. Top points have no row and are
fixed by the top kernel. A row mask agrees with the input kernel
permutation on its own row and fixes every point outside the row.
These are statements about actual permutations, before passage to the
quotient. They imply the invariant used by the register reader.
-/

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Faithful GI.RAM.FrameTable

section

variable {H Q I : Type} [Group H] [Group Q] {n : ℕ} [DecidableEq I] {C : Chart H Q I n}

structure Layout.Masked (L : C.Layout) : Prop where
  top : ∀ (x : C.top.ker) (y : Fin n), L.owner y = none → C.view.ρ.toPerm x.val y = y
  row : ∀ (i : I) (x : C.top.ker) (y : Fin n),
    C.view.ρ.toPerm (C.clip (Direct.singleton i) x.val) y =
      if L.owner y = some i then C.view.ρ.toPerm x.val y else y

end

namespace Cut

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} {N : List H} (h : C.Cut q π e N)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G) (z : Test H)
    [Fintype I] [DecidableEq I] (L : C.Layout) (data : h.Geometry L)

theorem frame_pointwise (mask : L.Masked) : Pointwise (h.frame B hb hg z L data) := by
  intro a x y
  obtain ⟨b,rfl⟩ := C.slotIndex.surjective a
  change (h.lift (C.slotIndex.symm (C.slotIndex b)) x).val.val y =
    if C.slotIndex (L.owner y) = C.slotIndex b then x.val.val y else y
  simp only [C.slotIndex.symm_apply_apply,C.slotIndex.injective.eq_iff]
  cases b with
  | none =>
    split
    · rename_i hy
      have eq := mask.top x y hy
      rw [data.action] at eq
      exact eq.symm
    · rfl
  | some i =>
    have eq := mask.row i x y
    rw [data.action] at eq
    exact eq

end Cut
end GI.Abelian.Preliminary.Cover.Chart
