module

public import GITheory.Algebra.Finite.Local

@[expose] public section

/-!
# Transporting a local orbit bound to encoded points

An injective equivariant interpretation preserves both stabilizers and
point equalities. This permits the orbit algorithm to run on an explicit
encoding while all geometric bounds are proved on the interpreted spaces.
-/

namespace GI.FiniteAlgebra.Transport

variable {G Y Z : Type*} [Group G] (ρ : RightAction G Y) (σ : RightAction G Z)
  (f : Y → Z) (hinj : Function.Injective f) (he : ∀ x g, f (ρ.act x g) = σ.act (f x) g)
  {B : ℕ} {K : Subgroup G}

include hinj he

theorem small_pullback {x : Y} (h : Small σ B K (f x)) : Small ρ B K x := by
  classical
  intro s hs
  rw [← Finset.card_image_of_injective s hinj]
  apply h
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨g,hg,rfl⟩ := hs z hz
  exact ⟨g,hg,(he x g).symm⟩

theorem stabilizer_pullback (x : Y) : ρ.stabilizer x = σ.stabilizer (f x) := by
  ext g
  rw [RightAction.mem_stabilizer, RightAction.mem_stabilizer, ← he, hinj.eq_iff]

theorem local_pullback (ps : List (Y × Y))
    (h : Local σ B K (ps.map (Prod.map f f))) : Local ρ B K ps := by
  induction ps generalizing K with
  | nil => trivial
  | cons z ps ih =>
    rw [List.map_cons, Local] at h
    rw [Local, stabilizer_pullback ρ σ f hinj he]
    exact ⟨small_pullback ρ σ f hinj he h.1, ih h.2⟩

theorem hits_pullback (ps : List (Y × Y)) (g : G) :
    Hits ρ ps g ↔ Hits σ (ps.map (Prod.map f f)) g := by
  induction ps with
  | nil => simp [Hits]
  | cons z ps ih =>
    rw [List.map_cons, Hits.cons, Hits.cons, ih, Prod.map_fst, Prod.map_snd, ← he, hinj.eq_iff]

end GI.FiniteAlgebra.Transport
