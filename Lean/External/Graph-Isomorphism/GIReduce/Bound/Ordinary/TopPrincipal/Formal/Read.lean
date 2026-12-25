module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Product

@[expose] public section

/-!
# Reading a local map on a moved slot

The source color equals the target color. Express the dependent
transport in that equality explicitly to compare with a linear map
written in the representative's coordinates.
-/

noncomputable section

namespace GI.Vector.Coordinates

open GI.Position.Batches.Mixed

variable {F G S τ β H : Type} [Group G] [Group H] [Field F]
    [Fintype S] [DecidableEq S] [DecidableEq τ] [Fintype β] [DecidableEq β]
    {B : β → Type} [∀ b, Fintype (B b)] [∀ b, DecidableEq (B b)]

def retype (U : τ → Type) {j k : τ} (e : j = k) (v : U j) : U k := by
  subst k
  exact v

namespace Table.Shift

variable {L : Table G S τ B} (D : L.Shift H)
    (a : ∀ b, H →* alternatingGroup (B b)) {U : τ → Type}
    [∀ j, AddCommGroup (U j)] [∀ j, Module F (U j)]
    (R : ∀ j, Normalized F (L.groups j) (U j))

private def shiftAt {i j : τ ⊕ β} (e : i = j) (u : G) (h : u ∈ L.layout.locals i) :
    Space F U i ≃ₗ[F] Space F U j := by
  subst j
  exact (L.actions R i).act ⟨u,h⟩

omit [DecidableEq S] [∀ b, DecidableEq (B b)] in
private theorem shiftAt_eq {i j : τ} (e : i = j) {u w : G}
    (hu : u ∈ L.groups i) (hw : w ∈ L.groups j) (he : u = w) (v : U i) :
    shiftAt R (congrArg Sum.inl e) u hu v = (R j).act ⟨w,hw⟩ (retype U e v) := by
  subst j u
  rfl

theorem image_read (g : H) (x : S)
    (v : ∀ y, L.layout.Small (Space F U) y) :
    (L.layout.smallMotion (L.actions R)).move (D.actual a g) v (L.slotEquiv.symm x) =
      (R (L.kind x)).act ⟨D.step g x,D.mem g x⟩
        (retype U (D.preserves g x) (v (L.slotEquiv.symm (D.π g x)))) := by
  exact shiftAt_eq R (D.preserves g x)
    (L.layout.local_mem (D.actual a g) (Sum.inl (D.π g x))) (D.mem g x)
    (D.step_actual a g x) (v (L.slotEquiv.symm (D.π g x)))

end Table.Shift
end GI.Vector.Coordinates
