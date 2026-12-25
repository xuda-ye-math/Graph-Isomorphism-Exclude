module

public import GIE.Search.Colors
public import GIE.Backend.Strings
public import GITheory.Graph.Recovery.Collect

@[expose] public section

/-! # A relation of forced images as two arrays of vertex colors -/

noncomputable section
namespace GIE.Search

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Pieces GIE.Cores GIE.Closure Equiv GIE.Trees GIE.Arrays GIE.Machine

variable {n b t : ℕ}

abbrev Pins (n : ℕ) := Fin n → Fin n → Prop
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

def bare (G : Graph n) : Ink n := ⟨G,fun _ => []⟩

def Works (G : Graph n) (b : ℕ) := (bare G).Pass b (degree b)

structure Room where
  n : ℕ
  pos : 0 < n
  G : Graph n
  H : Graph n
  b : ℕ
  lo : 2 ≤ b
  left : Works G b
  right : Works H b

variable (u : Room) (P : Pins u.n)

def price (L : Labels.Port) (u : Room) := max (degree u.b) (L.price u.b)

def accepts (p : Maps u.n) :=
  (∀ x y, u.G.Adj x y ↔ u.H.Adj (p x) (p y)) ∧ ∀ x y, P x y → p x = y

def hit := ∃ p, accepts u P p

def src (x : Fin u.n) := mask fun i => x = i ∧ ∃ y, P i y

def dst (y : Fin u.n) := mask fun i => P i y

theorem mask_eq (A B : Mark n) : mask A = mask B ↔ ∀ i, A i ↔ B i := by
  unfold mask
  rw [← Backend.array_eq,← Backend.array_eq,((GI.Auxiliary.SingleExponential.Coloring.bit.list.vector n).injective).eq_iff,funext_iff]
  simp only [binary_injective.eq_iff,eq_iff_iff]

theorem forced (p : Maps u.n) :
    (∀ x, dst u P (p x) = src u P x) ↔ ∀ x y, P x y → p x = y := by
  simp only [dst,src,mask_eq]
  constructor
  · intro h x y r
    have a := ((h (p.symm y) x).mp (by simpa using r)).1
    rw [← a,p.apply_symm_apply]
  · intro h x i
    constructor
    · exact fun r => ⟨(p.injective (h i _ r)).symm,_,r⟩
    · rintro ⟨rfl,y,r⟩
      rw [h x y r]
      exact r

def trial : Round where
  n := u.n
  pos := u.pos
  ink s := if s = 0 then ⟨u.G,src u P⟩ else ⟨u.H,dst u P⟩
  b := u.b
  lo := u.lo
  pass s := by
    split
    · exact (pass_color u.G (fun _ => []) _).mp u.left
    · exact (pass_color u.H (fun _ => []) _).mp u.right

theorem tested : Tables.iso (trial u P).toPairInput ↔ hit u P := by
  change (∃ p : Maps u.n, (∀ x, dst u P (p x) = src u P x) ∧
    (∀ x y, u.G.Adj x y ↔ u.H.Adj (p x) (p y))) ↔ _
  exact exists_congr fun p => (and_congr_left' (forced u P p)).trans and_comm

end GIE.Search
