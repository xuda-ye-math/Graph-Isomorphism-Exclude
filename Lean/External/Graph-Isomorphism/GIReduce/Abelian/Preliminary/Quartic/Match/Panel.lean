module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Isolation

@[expose] public section

/-!
# Converting a joint action to a complete panel

Each side works with its actual image in the product of the top and
the marked action. Only the proof of completeness needs a source
whose rows are isolated. It may have the same image as the actual
input without being equal to it.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Match.Motion

open Subgroup Function GI.Faithful GI.Faithful.Linked

variable {G Q I : Type} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    {π : G →* Q} {e : π.ker ≃* (∀ i, K i)} {E : ∀ i, Subgroup (K i)}
    {k w : ℕ} {u : I ≃ Fin k} (D : Motion π e E u w)

def window (X : Subgroup Q) : Window X k (k*w) where
  rows := D.rows.comp X.subtype
  owner := Wreath.disjointOwner u w
  active _ := true

variable {A S : Subgroup G} {X : Subgroup Q} (hA : A.map π = X)

def panel (hA : A.map π = X) : Panel (D.window X) (A.map D.image) where
  top := ((MonoidHom.fst Q _).comp (A.map D.image).subtype).codRestrict X fun g => by
    obtain ⟨⟨_,_⟩,x,hx,h⟩ := g
    rw [← hA]
    exact ⟨x,hx,congrArg Prod.fst h⟩
  onto := by
    rintro ⟨y,hy⟩
    rw [← hA] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨⟨D.image x,mem_map_of_mem _ hx⟩,rfl⟩
  action := (MonoidHom.snd _ _).comp (A.map D.image).subtype
  moves := by
    rintro ⟨_,x,hx,rfl⟩ z _
    exact ⟨rfl,D.moves x z⟩
  unused := fun _ _ h => (h rfl).elim

theorem same (he : A.map D.image = S.map D.image) {j i : I} (hh : Coupled π e E S j i) :
    (D.panel hA).Same (u j) (u i) := by
  intro g hg
  have hv : g.val ∈ S.map D.image := he.le g.property
  obtain ⟨x,hx,h⟩ := hv
  have ht : π x = 1 := (congrArg Prod.fst h).trans (congrArg Subtype.val hg)
  change (∀ z, Wreath.disjointOwner u w z = u j → g.val.2 z = z) ↔
    (∀ z, Wreath.disjointOwner u w z = u i → g.val.2 z = z)
  rw [← h]
  exact (D.silent ⟨x,ht⟩ j).trans ((hh ⟨x,ht⟩ hx).trans (D.silent ⟨x,ht⟩ i).symm)

theorem complete (he : A.map D.image = S.map D.image) (hs : Isolated π e E S) :
    (D.panel hA).Complete := by
  intro r g hg
  obtain ⟨i,rfl⟩ := u.surjective r
  have hv : g.val ∈ S.map D.image := he.le g.property
  obtain ⟨x,hx,h⟩ := hv
  have ht : π x = 1 := (congrArg Prod.fst h).trans (congrArg Subtype.val hg)
  obtain ⟨y,hy,hi,hj⟩ := hs i ⟨x,ht⟩ hx
  let b : A.map D.image := ⟨D.image y.val,he.symm ▸ mem_map_of_mem _ hy⟩
  refine ⟨b,Subtype.ext y.property,?_,?_⟩
  · change ∀ z, Wreath.disjointOwner u w z = u i → (g.val * (D.image y.val)⁻¹).2 z = z
    rw [← h,← map_inv,← map_mul]
    exact (D.silent ((⟨x,ht⟩ : π.ker)*y⁻¹) i).mpr hi
  intro r hn
  obtain ⟨j,rfl⟩ := u.surjective r
  exact (D.silent y j).mpr (hj j (fun h => hn (D.same hA he h)))

end GI.Abelian.Preliminary.Match.Motion
