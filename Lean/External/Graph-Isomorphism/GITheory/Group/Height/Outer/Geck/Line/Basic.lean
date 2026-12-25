module

public import GITheory.Group.Height.Outer.Geck.Lift.Root
public import GITheory.Group.Height.Outer.Geck.Positive.Direction

@[expose] public section

/-!
# Root coordinates from a chosen monomial representative

A frame records the choice of a signed simple root and a representative
carrying it to the desired root. The underlying root subgroup will be
independent of these choices, including in small characteristic.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    {k : Type*} [Field k] {s : Specialization K k}

def source (i : b.support) (minus : Bool) : ι :=
  if minus then P.reflectionPerm i i else i

variable [Fintype ι] [P.IsReduced] {j : ι}

def simpleElement (i : b.support) (minus : Bool) (a : K) : Rep b K :=
  if minus then negative i a else positive i a

theorem simpleElement_add (i : b.support) (minus : Bool) (a c : K) :
    simpleElement i minus (a+c) = simpleElement i minus a * simpleElement i minus c := by
  cases minus
  · exact positive_add i _ _
  exact negative_add i _ _

theorem simpleElement_zero (i : b.support) (minus : Bool) : simpleElement i minus (0:K) = 1 := by
  cases minus
  · exact positive_zero i
  exact negative_zero i

theorem simpleElement_mem (i : b.support) (minus : Bool) (a : K) :
    simpleElement i minus a ∈ group b K := by
  cases minus
  · exact positive_mem i a
  exact negative_mem i a

theorem simpleElement_entry (i : b.support) (minus : Bool) (a : K) :
    (matrix (simpleElement i minus a) - 1) (.inl i) (.inr (source i (!minus))) = a := by
  rw [Matrix.sub_apply,matrix_apply,Matrix.one_apply_ne (by simp),sub_zero]
  cases minus
  · change step i a (Pi.single (.inr (P.reflectionPerm i i)) 1) (.inl i) = a
    simp [step]
  simp [simpleElement,negative_left,source]

structure Frame (b : P.Base) (K : Type*) [Field K] (j : ι) where
  i : b.support
  minus : Bool
  g : monomial b K
  hit : P.weylGroupToPerm (weylHom b K g) (source i minus) = j

def frame (b : P.Base) (K : Type*) [Field K] (j : ι) : Frame b K j :=
  let i := (exists_simple_preimage b j).choose
  let w := (exists_simple_preimage b j).choose_spec.choose
  let g := (weylHom_surjective b K w).choose
  ⟨i,false,g,by
    rw [show weylHom b K g = w from (weylHom_surjective b K w).choose_spec]
    exact (exists_simple_preimage b j).choose_spec.choose_spec⟩

namespace Frame

def simple (K : Type*) [Field K] (i : b.support) (minus : Bool) :
    Frame b K (source i minus) := ⟨i,minus,1,by rw [map_one,map_one]; rfl⟩

variable (C : Frame b K j)

def element (a : K) : Rep b K :=
  C.g.val * simpleElement C.i C.minus a * C.g.val⁻¹

theorem element_add (a t : K) : C.element (a+t) = C.element a * C.element t := by
  simp only [element,simpleElement_add]
  group

theorem element_zero : C.element 0 = 1 := by
  rw [element,simpleElement_zero,mul_one,mul_inv_cancel]

theorem element_neg (a : K) : C.element (-a) = (C.element a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one,← element_add,neg_add_cancel,element_zero]

theorem element_mem (a : K) : C.element a ∈ group b K := by
  have hg := monomial_le b K C.g.property
  exact (group b K).mul_mem ((group b K).mul_mem hg (simpleElement_mem _ _ _))
    ((group b K).inv_mem hg)

theorem simple_element (i : b.support) (minus : Bool) (a : K) :
    (simple K i minus).element a = simpleElement i minus a := by
  simp [element,simple]

def read (x : Rep b K) : K :=
  (matrix (C.g.val⁻¹ * x * C.g.val) - 1) (.inl C.i) (.inr (source C.i (!C.minus)))

theorem read_element (a : K) : C.read (C.element a) = a := by
  rw [read,element]
  rw [show C.g.val⁻¹ * (C.g.val * simpleElement C.i C.minus a * C.g.val⁻¹) * C.g.val =
    simpleElement C.i C.minus a from by group]
  exact simpleElement_entry _ _ _

theorem element_injective : Function.Injective C.element :=
  Function.LeftInverse.injective C.read_element

def root : Subgroup (Rep b K) where
  carrier := Set.range C.element
  one_mem' := ⟨0,C.element_zero⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨c,rfl⟩
    exact ⟨_,C.element_add a c⟩
  inv_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,C.element_neg a⟩

theorem mem_root (x : Rep b K) : x ∈ C.root ↔ ∃ a, C.element a = x := Iff.rfl

theorem root_le : C.root ≤ group b K := by
  rintro _ ⟨a,rfl⟩
  exact C.element_mem a

def move (g : monomial b K) : Frame b K (P.weylGroupToPerm (weylHom b K g) j) :=
  ⟨C.i,C.minus,g*C.g,by rw [map_mul,map_mul,Equiv.Perm.mul_apply,C.hit]⟩

theorem move_element (g : monomial b K) (a : K) :
    (C.move g).element a = g.val * C.element a * g.val⁻¹ := by
  simp only [move,element,Subgroup.coe_mul]
  group

end Frame
end GI.Geck.Bruhat
