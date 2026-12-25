module

public import GIReduce.Bound.LogSquared.Chief.Affine
public import GIReduce.Bound.Ordinary.Elementary.Source

@[expose] public section

/-!
# Preserving the permutation origin on a section

Pull the subspace back inside the source subgroup before projecting
to the new module. Both conjugation identities descend, using the
same permutation witnesses and without increasing their degree.
-/

set_option autoImplicit false
namespace GI.LogSquared.Affine
open GI.Vector.Affine GI.Vector.Source
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M N : Frame.{0,0} p P d} {H : Type} [Group H]
    (O : Origin H M.action) (R : M.Source N)

def preimage : Subgroup H where
  carrier := {x | ∃ hx : x ∈ O.A, O.project ⟨x,hx⟩ ∈ R.part}
  one_mem' := ⟨O.A.one_mem, by change O.project 1 ∈ R.part; rw [O.identity]; exact R.part.zero_mem⟩
  mul_mem' := by
    rintro x y ⟨hx,hu⟩ ⟨hy,hv⟩
    refine ⟨O.A.mul_mem hx hy,?_⟩
    change O.project (⟨x,hx⟩ * ⟨y,hy⟩) ∈ R.part
    rw [O.mul]
    exact R.part.add_mem hu hv
  inv_mem' := by
    rintro x ⟨hx,hu⟩
    refine ⟨O.A.inv_mem hx,?_⟩
    change O.project (⟨x,hx⟩ : O.A)⁻¹ ∈ R.part
    rw [O.inverse]
    exact R.part.neg_mem hu

def entry (x : preimage O R) : R.part :=
  ⟨O.project ⟨x.val,x.property.choose⟩,x.property.choose_spec⟩

theorem onto : Function.Surjective (entry O R) := by
  intro v
  obtain ⟨y,hy⟩ := O.onto v.val
  exact ⟨⟨y.val,y.property,hy.symm ▸ v.property⟩,Subtype.ext hy⟩

theorem carry (g : H) (a : N.G)
    (h : Realizes H M.action O.A O.project g (R.embed a)) :
    Realizes H N.action (preimage O R) (R.project ∘ entry O R) g a := by
  intro x
  obtain ⟨y,hy,he⟩ := h ⟨x.val,x.property.choose⟩
  obtain ⟨z,hz,hw⟩ := R.carry a (entry O R x)
  have hu := he.trans hz
  exact ⟨⟨y.val,y.property,hu.symm ▸ z.property⟩,hy,
    (congrArg R.project (Subtype.ext hu)).trans hw.symm⟩

def descend : Origin H N.action where
  A := preimage O R
  project := R.project ∘ entry O R
  mul x y := by
    simp only [Function.comp_apply,← map_add]
    exact congrArg R.project (Subtype.ext
      (O.mul ⟨x.val,x.property.choose⟩ ⟨y.val,y.property.choose⟩))
  onto := R.onto.comp (onto O R)
  lift a := by
    obtain ⟨g,hg,hi⟩ := O.lift (R.embed a)
    exact ⟨g,carry O R g a hg,carry O R _ _ (by rwa [map_inv])⟩

theorem inherits {s : ℕ} (u : Chief.FromCover M s) (r : M.Source N) :
    Chief.FromCover N s := by
  obtain ⟨n,hn,K,⟨o⟩⟩ := u
  exact ⟨n,hn,K,⟨descend o r⟩⟩

end GI.LogSquared.Affine
