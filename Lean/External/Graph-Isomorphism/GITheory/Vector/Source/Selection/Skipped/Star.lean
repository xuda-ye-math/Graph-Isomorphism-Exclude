module

public import GITheory.Vector.Source.Selection.Inner

@[expose] public section

/-!
# Reading the selected simple coordinates

A slot consists of a layer and one coordinate of its simple power.
The simultaneous conjugation map restricted to the preimage of the
inner automorphisms surjects onto the full product of selected slots.
The coordinate equation identifies the conjugating element read back
from each of these slots.
-/

namespace GI.Vector.Source.Selection.Series

variable {G I : Type} [Group G] [LinearOrder I] (C : Series G I) {A S : Finset I}

abbrev Slot (B : Finset I) := Σ i : B, Fin (C.r i)

abbrev slotType {B : Finset I} (x : C.Slot B) := C.T x.1

def slotEmbedding (h : C.Greedy A S) : C.Slot S ↪ C.Slot A where
  toFun x := ⟨⟨x.1.val,h.1 x.1.property⟩,x.2⟩
  inj' := by
    rintro ⟨⟨i,hi⟩,x⟩ ⟨⟨j,hj⟩,y⟩ he
    have hij : i = j := congrArg (fun z : C.Slot A => z.1.val) he
    subst j
    have hxy : x = y := by
      exact eq_of_heq (Sigma.mk.inj he).2
    subst y
    rfl

theorem slotEmbedding_type (h : C.Greedy A S) (x : C.Slot S) :
    C.slotType (C.slotEmbedding h x) = C.slotType x := rfl

def star (S : Finset I) : Subgroup G :=
  (C.D S).comap (C.joint S).rangeRestrict

theorem mem_star (S : Finset I) (g : G) :
    g ∈ C.star S ↔ ∀ i : S, C.action i g ∈ Simple.inner (C.M i) :=
  C.mem_inners ((C.joint S) g)

def toD (S : Finset I) : C.star S →* C.D S :=
  ((C.joint S).rangeRestrict.comp (C.star S).subtype).codRestrict _ fun g => g.property

theorem toD_onto (S : Finset I) : Function.Surjective (C.toD S) := by
  intro d
  obtain ⟨g,hg⟩ := (C.joint S).rangeRestrict_surjective d.val
  have hg' : g ∈ C.star S := show (C.joint S).rangeRestrict g ∈ C.D S from hg.symm ▸ d.property
  exact ⟨⟨g,hg'⟩,Subtype.ext hg⟩

def flatten (S : Finset I) : (∀ i : S, C.M i) ≃* ∀ x : C.Slot S, C.slotType x where
  toFun t x := t x.1 x.2
  invFun t i j := t ⟨i,j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

noncomputable def read (h : C.Greedy A S) : C.star S →* ∀ x : C.Slot S, C.slotType x :=
  ((C.productEquiv h).trans (C.flatten S)).toMonoidHom.comp (C.toD S)

theorem read_onto (h : C.Greedy A S) : Function.Surjective (C.read h) :=
  ((C.productEquiv h).trans (C.flatten S)).surjective.comp (C.toD_onto S)

theorem read_action (h : C.Greedy A S) (g : C.star S) (i : S) :
    C.action i g.val = MulAut.conj (fun j => C.read h g ⟨i,j⟩) := by
  have he := congrArg (fun d : C.D S => d.val.val)
    ((C.productEquiv h).symm_apply_apply (C.toD S g))
  exact (congrFun he i).symm

theorem read_coordinate (h : C.Greedy A S) (g : C.star S) (i : S)
    (x : C.M i) (j : Fin (C.r i)) :
    C.action i g.val x j = C.read h g ⟨i,j⟩ * x j * (C.read h g ⟨i,j⟩)⁻¹ := by
  rw [C.read_action h g i]
  rfl

end GI.Vector.Source.Selection.Series
