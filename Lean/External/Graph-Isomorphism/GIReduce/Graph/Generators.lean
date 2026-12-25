module

public import GITheory.Graph.Lift
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

/-!
# Lists of generators for the graph reduction

The only new generators at a layer are independent swaps in individual
flag fibers. The list uses one position per ordered pair in a common
fiber, including redundant identities on the diagonal.
-/

noncomputable section

namespace GI.Graph

/-- Fix an enumeration of a finite carrier. Its order is immaterial for the proofs. -/
def elements (X : Type*) [Finite X] : List X := List.ofFn (Finite.equivFin X).symm

@[simp] theorem mem_elements {X : Type*} [Finite X] (x : X) : x ∈ elements X :=
  List.mem_ofFn.mpr ((Finite.equivFin X).symm.surjective x)

@[simp] theorem length_elements (X : Type*) [Finite X] : (elements X).length = Nat.card X :=
  List.length_ofFn

/-- Generators are supplied as elements of the group they generate. -/
structure Generators (A : Type*) [Group A] where
  elems : List A
  spans : Subgroup.closure {g | g ∈ elems} = ⊤

namespace Generators

variable {A B : Type*} [Group A] [Group B]

def all (A : Type*) [Group A] [Finite A] : Generators A where
  elems := elements A
  spans := top_unique fun a _ => Subgroup.subset_closure (mem_elements a)

theorem closure_subtype {K : Subgroup A} (s : Generators K) :
    Subgroup.closure (K.subtype '' {g | g ∈ s.elems}) = K := by
  rw [← MonoidHom.map_closure, s.spans, Subgroup.map_top, Subgroup.subtype_range]

/-- Images need only the images of the stored list. -/
def project (s : Generators A) (f : A →* B) (hf : Function.Surjective f) : Generators B where
  elems := s.elems.map f
  spans := by
    have h : {g | g ∈ s.elems.map f} = f '' {a | a ∈ s.elems} := by
      ext g
      exact List.mem_map
    rw [h, ← MonoidHom.map_closure, s.spans, Subgroup.map_top, MonoidHom.range_eq_top]
    exact hf

def image (s : Generators A) (f : A →* B) : Generators f.range :=
  s.project f.rangeRestrict f.rangeRestrict_surjective

/-- Project onto a subgroup identified by an independent exactness proof. -/
def onto (s : Generators A) (f : A →* B) (K : Subgroup B) (h : f.range = K) :
    Generators K :=
  s.project (f.codRestrict K (fun a => h ▸ MonoidHom.mem_range.mpr ⟨a, rfl⟩)) (by
    rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (show b ∈ f.range from h.symm ▸ hb)
    exact ⟨a, Subtype.ext ha⟩)

end Generators

section Product

variable {I : Type*} (B : I → Type*)

/-- A generator position chooses one fiber and an ordered pair within it. -/
abbrev SwapPos := Σ i, B i × B i

def singleSwap (p : SwapPos B) : (∀ i, Equiv.Perm (B i)) := by
  classical
  exact MonoidHom.mulSingle (fun i => Equiv.Perm (B i)) p.1 (Equiv.swap p.2.1 p.2.2)

def productGenerators [Finite I] [∀ i, Finite (B i)] :
    Generators (∀ i, Equiv.Perm (B i)) where
  elems := (elements (SwapPos B)).map (singleSwap B)
  spans := by
    classical
    let H := Subgroup.closure {g | g ∈ (elements (SwapPos B)).map (singleSwap B)}
    apply top_unique
    intro x _
    refine Subgroup.pi_mem_of_mulSingle_mem x (fun i => ?_)
    let f := MonoidHom.mulSingle (fun j => Equiv.Perm (B j)) i
    change f (x i) ∈ H
    induction x i using Equiv.Perm.swap_induction_on with
    | one => rw [map_one]; exact H.one_mem
    | swap_mul σ y z _ ih =>
      rw [map_mul]
      exact H.mul_mem (Subgroup.subset_closure
        (List.mem_map.mpr ⟨⟨i, y, z⟩, mem_elements _, rfl⟩)) ih

end Product

variable {V : Type*} {G : SimpleGraph V} {R : Set V} {k : ℕ}
  (K : Subgroup (Equiv.Perm (explored G R k)))

/-- Construct the flag permutation from its fiber actions, without an inverse search. -/
def kernelFromFibers :
    (∀ a : explored G R k, Equiv.Perm (FlagsAt a)) →* (base K).ker where
  toFun π := ⟨mkLift (1 : K) π, rfl⟩
  map_one' := by
    apply kernelToFibers_bijective.1
    rw [map_one]
    funext a
    exact Equiv.Perm.ext fun t => Subtype.ext (transportFlags_apply 1 _ t)
  map_mul' π τ := by
    apply kernelToFibers_bijective.1
    rw [map_mul]
    funext a
    apply Equiv.Perm.ext
    intro t
    apply Subtype.ext
    change transportFlags 1 (π * τ) t.val = transportFlags 1 π (transportFlags 1 τ t.val)
    rw [transportFlags_apply 1 (π * τ) t, transportFlags_apply 1 τ t]
    exact (transportFlags_apply 1 π (τ a t)).symm

theorem kernelToFrom (π : ∀ a : explored G R k, Equiv.Perm (FlagsAt a)) :
    kernelToFibers K (kernelFromFibers K π) = π := by
  funext a
  exact Equiv.Perm.ext fun t => Subtype.ext (transportFlags_apply 1 π t)

theorem kernelFromFibers_surjective : Function.Surjective (kernelFromFibers K) :=
  fun g => ⟨kernelToFibers K g, kernelToFibers_bijective.1 (kernelToFrom _ _)⟩

def kernelGenerators [Finite V] : Generators (base K).ker :=
  (productGenerators (fun a : explored G R k => FlagsAt a)).project
    (kernelFromFibers K) (kernelFromFibers_surjective K)

variable {K}

/-- Lift the available generators and add the local swaps. -/
def liftGenerators [Finite V] (hK : K ≤ stageGroup G R k) (s : Generators K) :
    Generators (liftGroup K) where
  elems := s.elems.map (numberedLift hK) ++ (kernelGenerators K).elems.map (base K).ker.subtype
  spans := by
    have h := lift_generators hK _ _ s.spans (kernelGenerators K).spans
    convert h using 2
    ext g
    simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_map, Set.mem_union, Set.mem_image]

/-- Ordered pairs in a common fiber inject into all ordered pairs of flags. -/
theorem swapPos_card_le [Finite V] :
    Nat.card (SwapPos (fun a : explored G R k => FlagsAt a)) ≤
      Nat.card (Flag G R k) * Nat.card (Flag G R k) := by
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun t : SwapPos (fun a : explored G R k => FlagsAt a) => (t.2.1.val, t.2.2.val)) ?_
  rintro ⟨a, ⟨f, hf⟩, ⟨g, hg⟩⟩ ⟨b, ⟨p, hp⟩, ⟨q, hq⟩⟩ h
  change (f, g) = (p, q) at h
  obtain rfl : f = p := congrArg Prod.fst h
  obtain rfl : g = q := congrArg Prod.snd h
  obtain rfl : a = b := hf.symm.trans hp
  rfl

theorem liftGenerators_length [Finite V] (hK : K ≤ stageGroup G R k) (s : Generators K) :
    (liftGenerators hK s).elems.length ≤
      s.elems.length + Nat.card (Flag G R k) * Nat.card (Flag G R k) := by
  simp only [liftGenerators, kernelGenerators, Generators.project, productGenerators,
    List.length_append, List.length_map, length_elements]
  exact Nat.add_le_add_left swapPos_card_le _

end GI.Graph
