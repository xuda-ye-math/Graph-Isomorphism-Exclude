module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Substitute
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Relative

@[expose] public section

/-!
# A single ambient dialogue for a family of restricted actions

A recursive subgroup keeps the original invisible kernel. All requests
are issued on the root cover. Separate work and call allowances let a
simple transport use the quartic work scale while keeping short requests
and all auxiliary domains at their original sizes.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables GI.Bound

variable {p d k s : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {G L : Type} [Group G] [Group L]

structure Subframe (N : GI.Vector.Affine.Frame.{0,0} p P d) (μ : N.G →* L)
    (M : GI.Vector.Affine.Frame.{0,0} p P d) where
  into : M.G →* N.G
  inj : Function.Injective into
  reads : ∀ g i, N.π.act i (into g) = M.π.act i g
  full : μ.ker ≤ into.range
  fixed : (μ.comp into).ker ≤ M.action.left.ker

def Subframe.root (N : GI.Vector.Affine.Frame.{0,0} p P d) (μ : N.G →* L)
    (h : μ.ker ≤ N.action.left.ker) : Subframe N μ N where
  into := MonoidHom.id _
  inj := Function.injective_id
  reads _ _ := rfl
  full x _ := ⟨x,rfl⟩
  fixed := h

structure Stage (d n : ℕ) (r : Rates) (R : Numbered k s G) (μ : G →* L)
    {α : Type} (good : α → Prop) (work calls : ℕ) where
  body : Dialogue d r n G k α
  valid : Sound (fun z => Projected s μ z.val) body good
  priced : ∀ f, Query.Within (fun z => z.val.measure R) f body
    ⟨work,calls,r.localPrice.bits.eval (Scales.mk d).P n⟩

end GI.Vector.Homogeneous.Terminal
