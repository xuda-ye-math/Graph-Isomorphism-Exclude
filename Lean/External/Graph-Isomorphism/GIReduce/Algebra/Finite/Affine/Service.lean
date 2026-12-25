module

public import GIReduce.Algebra.Finite.Affine.Full
public import GIReduce.Algebra.Finite.Affine.Principal
public import GITheory.Group.Maps.Derived

@[expose] public section

/-!
# Commuting irreducible affine transport from generators

Compute generators of the commutator subgroup by normal closure and
test their displacements. A nonzero displacement gives all translations.
Otherwise an additive or multiplicative preimage suffices. The choice
of branch uses the computed generators only.
-/

namespace GI.FiniteAlgebra.LinearRight

open Transport

variable {G P V : Type*} [Group G] [DecidableEq G] {p : ℕ} [Fact p.Prime]
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [Fintype P] [DecidableEq P]
    (ρ : LinearRight (ZMod p) G V) [ρ.Scalar] (π : RightAction G P)
    (xs : List P) (s : List G) (hs : listGroup s = ⊤)
    (a : Coordinates (ZMod p) V)
    (hπ : Function.Injective π.toPerm) (hx : ∀ x, x ∈ xs)
    (f : G → V) (hf : ρ.Cocycle f)

section Derived

variable [DecidableEq V] (ds : List G) (hd : listGroup ds = commutator G)

def fromDerived (v : V) : Option (GeneratorCoset G) :=
  if ds.all (fun g => decide (f g = 0)) then
    let d := ρ.opCoordinates s a hs
    let _ := d.decEq
    ρ.principal π xs s a d f v
  else
    full f s (translationFiber a π xs f ds hd) v

include hf hπ hx in
theorem fromDerived_exact (v : V) :
    answers (ρ.fromDerived π xs s hs a f ds hd v) = {g | f g = v} := by
  rw [fromDerived]
  split
  next hz =>
    have h₁ : commutator G ≤ ρ.cocycleKernel f hf := by
      rw [← hd]
      exact (Subgroup.closure_le _).mpr (fun n hn => show f n = 0 from of_decide_eq_true
        (List.all_eq_true.mp hz n hn))
    let d := ρ.opCoordinates s a hs
    let _ := d.decEq
    exact ρ.principal_exact π xs s hs a d hπ hx f hf (fun n hn => h₁ hn) v
  next hn =>
    simp only [List.all_eq_true,decide_eq_true_eq] at hn
    push Not at hn
    obtain ⟨n,hm,he⟩ := hn
    have ht : n ∈ commutator G := by rw [← hd]; exact Subgroup.subset_closure hm
    exact full_exact ρ f hf s hs _
      (fun w => translationFiber_exact a π xs f ρ hf ds hd w hπ hx)
      (ρ.all_translations f hf ht he) v

end Derived

def scalarFiber (v : V) : Option (GeneratorCoset G) :=
  let ds := NormalList.derived π xs s 1
  let _ := a.decEq
  ρ.fromDerived π xs s hs a f ds
    ((NormalList.derived_correct π xs s hπ hx hs 1).trans (Subgroup.derivedSeries_one G)) v

include hf in
theorem scalarFiber_exact (v : V) :
    answers (ρ.scalarFiber π xs s hs a hπ hx f v) = {g | f g = v} :=
  let _ := a.decEq
  ρ.fromDerived_exact π xs s hs a hπ hx f hf _ _ v

def scalarAffine (x y : V) : Option (GeneratorCoset G) :=
  ρ.scalarFiber π xs s hs a hπ hx (fun g => ρ.act g x + f g - x) (y - x)

include hf in
theorem scalarAffine_exact (x y : V) :
    answers (ρ.scalarAffine π xs s hs a hπ hx f x y) =
      {g | (ρ.affine f hf).act x g = y} := by
  have hc : ρ.Cocycle (fun g => ρ.act g x + f g - x) := by
    intro g h
    dsimp only
    rw [ρ.act_mul,hf,map_sub,map_add]
    abel
  rw [scalarAffine,ρ.scalarFiber_exact π xs s hs a hπ hx _ hc]
  ext g
  exact sub_left_inj

end GI.FiniteAlgebra.LinearRight
