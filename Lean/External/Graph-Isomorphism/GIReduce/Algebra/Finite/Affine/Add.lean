module

public import GIReduce.Algebra.Finite.Additive
public import GIReduce.Algebra.Finite.Solve
public import GITheory.Algebra.Finite.Scalar.Cocycle

@[expose] public section

/-!
# Additive preimages on the translation subgroup

A separating family of linear forms embeds the translation space into
a coordinate space over the prime field. Neither independence nor an
inverse coordinate transform is needed for the preimage calculation.
-/

namespace GI.FiniteAlgebra.Transport

variable {G P V : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    [AddCommGroup V] [Module (ZMod p) V]

def asMembers (N : Subgroup G) (ds : List G) (hd : listGroup ds = N) : List N :=
  ds.attach.map fun z => ⟨z.val,hd ▸ (show z.val ∈ listGroup ds from
    Subgroup.subset_closure z.property)⟩

theorem asMembers_generated (N : Subgroup G) (ds : List G) (hd : listGroup ds = N) :
    listGroup (asMembers N ds hd) = ⊤ := by
  apply Subgroup.map_injective N.subtype_injective
  have he : (asMembers N ds hd).map N.subtype = ds := by
    rw [asMembers,List.map_map]
    exact (List.attach_map_val (l := ds) (f := id)).trans (List.map_id _)
  rw [← listGroup_map,he,hd,Subgroup.map_top,Subgroup.subtype_range]

variable (a : Coordinates (ZMod p) V)

def probe (v : V) : VectorGroup a.tests.length p :=
  Multiplicative.ofAdd fun i => a.tests.get i v

theorem probe_add (x y : V) : probe a (x+y) = probe a x * probe a y := by
  apply Multiplicative.toAdd.injective
  funext i
  exact map_add (a.tests.get i) x y

theorem probe_injective : Function.Injective (probe a) := by
  intro x y he
  apply sub_eq_zero.mp
  apply a.separates
  intro c hc
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
  rw [map_sub,sub_eq_zero]
  exact congrArg (fun z : VectorGroup a.tests.length p => Multiplicative.toAdd z i) he

variable [Fintype P] [DecidableEq P] (π : RightAction G P)
  (xs : List P) (s : List G) (f : G → V)

def additiveFiber (v : V) : Option (GeneratorCoset G) :=
  additive a.tests.length p π xs (s.map fun g => (g,probe a (f g))) (probe a v)

theorem additiveFiber_exact (v : V) (hπ : Function.Injective π.toPerm)
    (hx : ∀ x, x ∈ xs) (hs : listGroup s = ⊤)
    (ha : ∀ g h, f (g*h) = f g + f h) :
    answers (additiveFiber a π xs s f v) = {g | f g = v} := by
  let φ : G →* VectorGroup a.tests.length p := {
    toFun g := probe a (f g)
    map_mul' g h := (congrArg (probe a) (ha g h)).trans (probe_add a _ _)
    map_one' := by
      have h := ha 1 1
      rw [one_mul] at h
      have h₁ := add_left_cancel ((add_zero _).trans h)
      change probe a (f 1) = 1
      rw [← h₁]
      apply Multiplicative.toAdd.injective
      funext i
      exact map_zero (a.tests.get i) }
  have he := additive_correct a.tests.length p π xs
    (s.map fun g => (g,probe a (f g))) (probe a v) hπ hx φ (by
      intro z hz
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
      rfl) (by simpa [Function.comp_def] using hs)
  rw [additiveFiber,he]
  ext g
  exact (probe_injective a).eq_iff

variable (ρ : LinearRight (ZMod p) G V) [ρ.Scalar] (hf : ρ.Cocycle f)
    (ds : List G) (hd : listGroup ds = commutator G)

def translationFiber (v : V) : Option (GeneratorCoset (commutator G)) :=
  additiveFiber a (π.comap (commutator G).subtype) xs
    (asMembers (commutator G) ds hd) (fun g => f g.val) v

include hf in
theorem translationFiber_exact (v : V) (hπ : Function.Injective π.toPerm)
    (hx : ∀ x, x ∈ xs) :
    answers (translationFiber a π xs f ds hd v) = {g | f g.val = v} :=
  additiveFiber_exact _ _ _ _ _ _ (fun _ _ he => Subtype.ext (hπ he)) hx
    (asMembers_generated _ _ hd) (fun g h => ρ.translation_mul f hf g.val h.property)

end GI.FiniteAlgebra.Transport
