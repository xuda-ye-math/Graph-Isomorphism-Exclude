module

public import GITheory.Group.Orthogonal.Plane

@[expose] public section

/-!
# Incidence of split maximal singular subspaces

Two such subspaces stabilized by each other's elementary shears
intersect in at least a hyperplane. A third one would force either
an equality or an incompatible shear. This argument does not require
a coordinatized Witt flag.
-/

namespace GI.Height.OuterBudget.Quad.Recognize

open QuadraticMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {Q : QuadraticForm F V} {A B C : Submodule F V}

/-- A totally singular subspace equal to its polar perpendicular. -/
structure Full (Q : QuadraticForm F V) (A : Submodule F V) : Prop where
  singular : ∀ x ∈ A, Q x = 0
  complete : ∀ x, (∀ u ∈ A, polar Q x u = 0) → x ∈ A

/-- The displacement of every elementary shear on a pair of
directions in the first space lies in the second space. -/
def Linked (Q : QuadraticForm F V) (A B : Submodule F V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ∀ x ∈ B, polar Q x u • v - polar Q x v • u ∈ B

theorem Full.orth (h : Full Q A) {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    polar Q x y = 0 := by
  have he := h.singular _ (A.add_mem hx hy)
  rwa [QuadraticMap.map_add Q,h.singular _ hx,h.singular _ hy,zero_add,zero_add] at he

theorem Full.eq (ha : Full Q A) (hb : Full Q B) (h : A ≤ B) : A = B :=
  le_antisymm h (fun x hx => ha.complete x (fun _ hy => hb.orth hx (h hy)))

theorem Full.witness (ha : Full Q A) {x : V} (hx : x ∉ A) :
    ∃ u ∈ A, polar Q x u ≠ 0 := by
  by_contra! h
  exact hx (ha.complete x h)

theorem Linked.perp (hab : Linked Q A B) (ha : Full Q A) {x u : V}
    (hx : x ∈ B) (hn : x ∉ A) (hu : u ∈ A) (hp : polar Q x u = 0) : u ∈ B := by
  obtain ⟨v,hv,he⟩ := ha.witness hn
  have hh := hab v hv u hu x hx
  rwa [hp,zero_smul,sub_zero,B.smul_mem_iff he] at hh

theorem common (ha : Full Q A) (hb : Full Q B) (hc : Full Q C)
    (hab : Linked Q A B) (hcb : Linked Q C B) (hac : A ≠ C) :
    A ⊓ C ≤ B := by
  obtain ⟨y,hy,hn⟩ := Set.not_subset.mp
    (show ¬ (C : Set V) ⊆ A from fun h => hac (hc.eq ha h).symm)
  intro u hu
  apply hb.complete
  intro x hx
  rw [polar_comm]
  by_contra h
  let z := polar Q x u • y - polar Q x y • u
  have hz : z ∈ B := hcb u hu.2 y hy x hx
  have hz' : z ∈ C := C.sub_mem (C.smul_mem _ hy) (C.smul_mem _ hu.2)
  have hza : z ∉ A := by
    intro he
    have hm := A.add_mem he (A.smul_mem (polar Q x y) hu.1)
    rw [show z = _ from rfl,sub_add_cancel,A.smul_mem_iff h] at hm
    exact hn hm
  exact h (hb.orth hx (hab.perp ha hz hza hu.1 (hc.orth hz' hu.2)))

theorem full_unique (ha : Full Q A) (hb : Full Q B) (hc : Full Q C)
    (hab : Linked Q A B) (hac : Linked Q A C)
    (hbc : Linked Q B C) (hcb : Linked Q C B)
    (h₁ : A ≠ B) (h₂ : A ≠ C) : B = C := by
  obtain ⟨y,hy,hn⟩ := Set.not_subset.mp
    (show ¬ (C : Set V) ⊆ A from fun h => h₂ (hc.eq ha h).symm)
  obtain ⟨u,hu,hu'⟩ := ha.witness hn
  apply hb.eq hc
  intro x hx
  by_cases hxa : x ∈ A
  · exact common ha hc hb hac hbc h₁ (show x ∈ A ⊓ B from ⟨hxa,hx⟩)
  let c := polar Q x u / polar Q y u
  have hca : x - c • y ∈ A := by
    apply ha.complete
    intro v hv
    have hw := hac u hu v hv y hy
    have hw' := A.sub_mem (A.smul_mem (polar Q y u) hv) (A.smul_mem (polar Q y v) hu)
    have h := hb.orth hx (common ha hb hc hab hcb h₂
      (show _ ∈ A ⊓ C from ⟨hw',hw⟩))
    rw [polar_sub_right,polar_smul_right,polar_smul_right,smul_eq_mul,smul_eq_mul] at h
    rw [polar_sub_left,polar_smul_left,smul_eq_mul,sub_eq_zero]
    unfold c
    rw [div_mul_eq_mul_div,eq_div_iff hu',mul_comm _ (polar Q y u),mul_comm _ (polar Q y v)]
    exact sub_eq_zero.mp h
  have hn' : c ≠ 0 := by
    intro he
    rw [he,zero_smul,sub_zero] at hca
    exact hxa hca
  have he := hb.singular x hx
  have he' : Q (c • y + (x - c • y)) = 0 := by rwa [add_sub_cancel]
  rw [QuadraticMap.map_add Q,QuadraticMap.map_smul Q,hc.singular y hy,smul_zero,
    ha.singular _ hca,zero_add,zero_add,polar_smul_left,smul_eq_mul] at he'
  have hcy := hac.perp ha hy hn hca ((mul_eq_zero.mp he').resolve_left hn')
  simpa only [add_sub_cancel] using C.add_mem (C.smul_mem c hy) hcy

end GI.Height.OuterBudget.Quad.Recognize
