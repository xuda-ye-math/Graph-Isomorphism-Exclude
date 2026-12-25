module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Cheap

@[expose] public section

/-!
# Removing entirely trivial rows

Keep the original top and the original denominator. The new chart
has only the top slot, independently of the number of erased rows.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Service GI.Faithful GI.Height GI.Faithful.Ordinary.Frame

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] (C : Chart H Q I n)

def eraseRows : Chart H Q Empty n where
  view := C.view
  top := C.top
  roots := C.roots
  generated := C.generated
  invisible := C.invisible
  clip _ _ := 1
  rows := []
  complete i := nomatch i

def erasedLayout : C.eraseRows.Layout where
  owner _ := none
  slots := 1
  equivariant _ _ := rfl
  trivial _ _ := rfl
  fixed _ := rfl

namespace Valid

variable {C} {K : I → Type} [∀ i, Group (K i)]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    (h : C.Valid q π e) (small : ∀ i, Subsingleton (K i))

def emptyProduct (e : π.ker ≃* (∀ i, K i)) (small : ∀ i, Subsingleton (K i)) :
    π.ker ≃* (∀ _ : Empty, Unit) where
  toFun _ := 1
  invFun _ := 1
  left_inv _ := e.injective (funext fun i => (small i).elim _ _)
  right_inv _ := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _

include h in
theorem erased : C.eraseRows.Valid q π (emptyProduct e small) :=
  ⟨h.top,h.onto,h.denominator,fun _ _ _ => ⟨1,(map_one q).symm,fun i => nomatch i⟩⟩

theorem erasedGeometry (action : C.view.ρ.toPerm = H.subtype) (degree : t ≤ n) :
    (h.erased small).plain_cut.Geometry C.erasedLayout :=
  ⟨action,degree,⟨(fun i => nomatch i),fun _ _ i => nomatch i⟩,fun i => nomatch i⟩

end Valid
end GI.Abelian.Preliminary.Cover.Chart
