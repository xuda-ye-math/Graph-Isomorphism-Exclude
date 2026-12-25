module

public import GIReduce.Bound.Ordinary.Diagonal.Detect
public import GITheory.Bound.Diagonal.Equalizer

@[expose] public section

/-!
# A concrete pair of numbered row actions

The two coordinate actions may come from a correlated subgroup.
Disjoint copies give the sifting problem for detecting links.
The square gives a partial binary matching problem for solving
the shifted equality constraints.
-/

namespace GI.Faithful.Linked

structure Paired (d m s k n : ℕ) (G Q : Type) [Group G] [Group Q] where
  system : Twin G Q k n
  cover : G →* Perm m
  faithful : Function.Injective cover
  generators : List G
  generated : listGroup generators = ⊤
  numbered : Numbered d s Q
  onto : Function.Surjective system.top
  incidence : Fin k → Fin n → Bool
  incidence_eq : ∀ i x, incidence i x = true ↔ x ∈ system.fiber i

namespace Paired

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Paired d m s k n G Q)

abbrev B := x.system

def sides : Input d m s (2*k) (2*n) G Q where
  system := x.B.sides
  source _ := false
  target _ := false
  cover := x.cover
  faithful := x.faithful
  generators := x.generators
  generated := x.generated
  numbered := x.numbered
  onto := x.onto
  incidence i y :=
    let j := finProdFinEquiv.symm i
    let z := finProdFinEquiv.symm y
    decide (j.1 = z.1) && x.incidence j.2 z.2
  incidence_eq := by
    intro i y
    obtain ⟨⟨r,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨t,z⟩,rfl⟩ := finProdFinEquiv.surjective y
    simp only [Equiv.symm_apply_apply,Bool.and_eq_true,decide_eq_true_eq,x.incidence_eq]
    constructor
    · rintro ⟨rfl,h⟩
      exact ⟨_,_,_,rfl,rfl,h⟩
    rintro ⟨u,l,w,he,hf,hw⟩
    have h₁ : (r,j) = (u,l) := finProdFinEquiv.injective he
    have h₂ : (t,z) = (u,w) := finProdFinEquiv.injective hf
    cases h₁
    cases h₂
    exact ⟨rfl,hw⟩

def diagonal (u v : Perm n) : Input d m s k (n*n) G Q where
  system := x.B.square
  source := Twin.mark n
  target := Twin.shifted u v
  cover := x.cover
  faithful := x.faithful
  generators := x.generators
  generated := x.generated
  numbered := x.numbered
  onto := x.onto
  incidence i y :=
    let z := finProdFinEquiv.symm y
    x.incidence i z.1 && x.incidence i z.2
  incidence_eq := by
    intro i y
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective y
    simp only [Equiv.symm_apply_apply,Bool.and_eq_true,x.incidence_eq]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨_,ha,_,hb,rfl⟩
    rintro ⟨p,hp,q,hq,he⟩
    have h : (a,b) = (p,q) := finProdFinEquiv.injective he
    cases h
    exact ⟨hp,hq⟩

abbrev parts := x.B.parts x.sides.labeling

def test := x.sides.regather.test

theorem test_iff : x.test = true ↔ x.sides.labeling.grouped.Independent :=
  x.sides.detected_iff

theorem linked (h : x.test = true) :
    Nonempty (Linkage (S := x.B.square) x.parts (Twin.mark n)) :=
  ⟨x.B.linkage _ (x.test_iff.mp h)⟩

end Paired
end GI.Faithful.Linked
