module

public import GITheory.Group.Linear.Orbit.Test
public import GITheory.Group.Linear.Orbit.Span
public import GITheory.Group.Linear.Orbit.Choice

@[expose] public section

/-!
# Computing the orbit decompositions

The only group elements inspected are the generators and the orbit
representatives obtained from them. The algorithm takes an orbit
basis, links each orbit point to the essential basis vectors, closes
the links under equivalence and the group action, and numbers the
classes that meet the orbit.
-/

namespace GI.Linear.Scan

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq V] [Fintype V]
    {H : Subgroup (V ≃ₗ[K] V)} (s : List H) (x : V)

def points : List V := (Sift.orbitReps (action H) x s).map ((action H).act x)

theorem mem_points (hs : listGroup s = ⊤) (y : V) : y ∈ points s x ↔ y ∈ orbit H x := by
  rw [points,List.mem_map]
  constructor
  · rintro ⟨g,_,rfl⟩
    exact ⟨g⁻¹,rfl⟩
  rintro ⟨g,rfl⟩
  exact Sift.orbitReps_complete (action H) x s
    (show g⁻¹ ∈ listGroup s from hs.symm ▸ Subgroup.mem_top _)

theorem points_length : (points s x).length ≤ Fintype.card V := by
  rw [points,List.length_map]
  exact Sift.orbitReps_length _ _ _

variable [Fintype K]

def links (K : Type*) [Field K] [Module K V] [Fintype K] (o : List V) (S : Finset V) :
    Finset (V × V) :=
  (o.toFinset ×ˢ S).filter fun p => p.1 ∉ span K (S.erase p.2)

theorem mem_links {o : List V} {S : Finset V} (y b : V) :
    (y,b) ∈ links K o S ↔ y ∈ o ∧ b ∈ S ∧ y ∉ Submodule.span K ((S : Set V) \ {b}) := by
  simp only [links,Finset.mem_filter,Finset.mem_product,List.mem_toFinset,mem_span,
    Finset.coe_erase,and_assoc]

variable (pts : List V) (hpts : ∀ y, y ∈ pts) (hs : listGroup s = ⊤)
    (hi : Irreducible H.subtype) (hx : x ≠ 0)

abbrev relationDecidable {R : Finset (V × V)}
    (hfix : GI.Blocks.pass (action H) pts s R = R) :
    DecidableRel (GI.Blocks.asSetoid (action H) pts s hpts hfix).r :=
  fun a b => inferInstanceAs (Decidable ((a,b) ∈ R))

def scan : Colors H x := by
  let o := points s x
  have ho : ∀ y, y ∈ o ↔ y ∈ orbit H x := mem_points s x hs
  let S := greedy K o
  have hsub : ∀ b ∈ S, b ∈ orbit H x := fun b hb => (ho b).mp (greedy_subset K o b hb)
  have hspan : Submodule.span K (S : Set V) = ⊤ := by
    rw [eq_top_iff,← hi.orbit_span hx]
    exact Submodule.span_le.mpr fun y hy => greedy_spans K o y ((ho y).mpr hy)
  let R := links K o S
  let A := action H
  have hfix := GI.Blocks.close_fixed A pts s R
  let r := GI.Blocks.asSetoid A pts s hpts hfix
  let _ : DecidableRel r.r := relationDecidable s pts hpts hfix
  let L := numberClasses o ho ⟨x,orbit_self H x⟩ r
  refine ⟨L.val,S,hsub,greedy_indep K o,hspan,?_,?_,?_⟩
  · intro y hy b hb he
    apply (L.property y hy b (hsub b hb)).mpr
    exact GI.Blocks.close_contains A pts s R
      ((mem_links (K := K) y b).mpr ⟨(ho _).mpr hy,hb,he⟩)
  · intro g y hy z hz he
    apply (L.property _ (orbit_move g hy) _ (orbit_move g hz)).mpr
    exact GI.Blocks.asSetoid_invariant A pts s hpts hs hfix
      ((L.property y hy z hz).mp he) g⁻¹
  intro T ht he b hb hn
  have hl : GI.Blocks.Refines R (same H x) := by
    rintro ⟨a,u⟩ ha
    obtain ⟨ha',hu,hc⟩ := (mem_links (K := K) a u).mp ha
    exact same_of_essential hsub hspan ((ho _).mp ha') hu hc
  have hh := GI.Blocks.close_refines A pts s invariant hl
  have hr := (L.property b (hsub _ hb) x (orbit_self H x)).mp hn
  exact (@hh (b,x) hr T ht).mpr he

end GI.Linear.Scan
