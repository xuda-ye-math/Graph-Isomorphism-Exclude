module

public import GIE.Restriction.Terminal
public import GIE.Boundary.Merge

@[expose] public section

/-! # A coset on the two closures in increasing vertex order -/

noncomputable section
namespace GIE.Lift.Expansion

open GI GI.RAM GI.FiniteAlgebra.Transport GIE.Closure GIE.Boundary
open GIE.Transport

variable (u : Expansion) (S : CoprimeSolver)

abbrev left := u.A.domain u.t
abbrev right := u.B.domain u.t
abbrev size := amount u.left

def projection : Boundary.Image u.n u.size where
  left := u.left
  right := u.right
  bound := le_rfl
  source := (u.output S).map Candidate.z
  good _ h x := ((restricts S (u := u) h).1 x).symm

def projected := Window.compact (u.projection S).result

def Allowed (q : Maps u.n) : Prop :=
  ∃ z ∈ Candidate.members u.seed, ∀ i, u.B.seed i → z i = q i

def Genuine (q : Maps u.n) : Prop := u.A.Matches u.B q ∧ u.Allowed q

/-- A slot map is the restriction of a seed-compatible bijection.
It need not preserve the graph away from the seeds. -/
def Contract (r : Candidate.Result u.size) : Prop :=
  Short r ∧
  (∀ c, r = some c → GammaHat u.t (listGroup c.generators)) ∧
  (∀ v ∈ answers r, ∃ q : Maps u.n, Shows u.left u.right q v ∧ u.Obeys q) ∧
  (∀ f, u.Genuine f → ∃ v ∈ answers r, Shows u.left u.right f v)

theorem projected_iff (v : Maps u.size) :
    v ∈ answers (u.projected S) ↔
      ∃ q ∈ Candidate.members (u.output S), Shows u.left u.right q v := by
  rw [projected,compact_eq]
  exact (u.projection S).exact

theorem projected_small (c : GeneratorCoset (Maps u.size)) (hc : u.projected S = some c) :
    GammaHat u.t (listGroup c.generators) := by
  let I := u.projection S
  cases e : u.output S with
  | none =>
    have z : I.source = none := by simp [I,projection,e]
    change Window.compact I.result = _ at hc
    rw [I.none_case z] at hc
    cases hc
  | some a =>
    have z : I.source = some a.z := by simp [I,projection,e]
    let d := I.live a.z z
    have h : GammaHat u.t (listGroup d.result.generators) := by
      rw [d.generated]
      exact GammaHat.of_surjective d.hom.rangeRestrict d.hom.rangeRestrict_surjective a.small
    apply Occurrences.smaller _ h
    apply Lift.underlying (a := c) (b := d.result)
    have eq : answers (u.projected S) = answers (some d.result) := by
      rw [projected,compact_eq]
      exact congrArg answers (I.some_case z)
    rw [hc] at eq
    exact le_of_eq eq

theorem meets : u.Contract (u.projected S) := by
  refine ⟨compact_short _,u.projected_small S,?_,?_⟩
  · intro v hv
    obtain ⟨q,hq,e⟩ := (u.projected_iff S v).mp hv
    exact ⟨q,e,(restricts S hq).2⟩
  · intro f h
    obtain ⟨q,hq,e⟩ := complete S h.1 h.2
    have a : MapsTo u.left u.right q := (u.projection S).good q hq
    have b : MapsTo u.left u.right f :=
      fun x => (equivariant f h.1.color h.1.arc h.1.seed u.t x).symm
    have k := restriction a (le_refl u.size)
    exact ⟨_,(u.projected_iff S _).mpr ⟨q,hq,k⟩,adjust k b e⟩

end GIE.Lift.Expansion
