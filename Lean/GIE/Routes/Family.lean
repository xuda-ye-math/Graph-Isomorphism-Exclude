module

public import GIE.Routes.Line

@[expose] public section

/-! # A minimum-total-charge family of vertex-disjoint arms -/

noncomputable section
namespace GIE.Routes

open Finset GIE.Flow GIE.Packing GIE.Density
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B D U : Finset V} {x y z : V}
variable {M : Finset (Finset V)}
variable {I : Type} {a : I ↪ V} {f : I → Line G} {i j r : I} {p q : Line G}

structure Family (U : Finset V) (M : Finset (Finset V))
    (a : I ↪ V) (f : I → Line G) : Prop where
  path : ∀ i, Line.Valid U M (a i) (f i)
  sep : ∀ ⦃i j⦄, i ≠ j → (f i).compatible (f j)

theorem Family.unique (s : Family U M a f) {i j : I} (e : (f i).dest = (f j).dest) :
    i = j := Classical.byContradiction fun k => (s.sep k).1 e

theorem Family.single (s : Family U M a f) (v : Line.Valid U M (a i) p)
    (b : ∀ j, j ≠ i → p.compatible (f j)) [DecidableEq I] :
    Family U M a (Function.update f i p) := by
  constructor
  · intro j
    by_cases e : j = i
    · subst j; rwa [Function.update_self]
    · rw [Function.update_of_ne e]; exact s.path _
  · intro x y h
    by_cases e : x = i
    · subst x
      rw [Function.update_self,Function.update_of_ne h.symm]
      exact b y h.symm
    rw [Function.update_of_ne e]
    by_cases l : y = i
    · subst y
      rw [Function.update_self]
      exact (b x e).swap
    rw [Function.update_of_ne l]
    exact s.sep h

theorem Family.two (s : Family U M a f) (d : i ≠ j)
    (u : Line.Valid U M (a i) p) (v : Line.Valid U M (a j) q)
    (k : p.compatible q)
    (b : ∀ l, l ≠ i → l ≠ j → p.compatible (f l) ∧ q.compatible (f l))
    [DecidableEq I] :
    Family U M a (Function.update (Function.update f i p) j q) := by
  have e (l) (h : l ≠ i) (t : l ≠ j) :
      (Function.update (Function.update f i p) j q) l = f l := by
    rw [Function.update_of_ne t,Function.update_of_ne h]
  have l : (Function.update (Function.update f i p) j q) i = p := by
    rw [Function.update_of_ne d,Function.update_self]
  constructor
  · intro z
    by_cases c : z = i
    · subst z; rwa [l]
    by_cases g : z = j
    · subst z; rwa [Function.update_self]
    rw [e z c g]
    exact s.path z
  · intro x y m
    by_cases c : x = i
    · subst x
      rw [l]
      by_cases g : y = j
      · subst y; rwa [Function.update_self]
      rw [e y m.symm g]; exact (b _ m.symm g).1
    by_cases g : x = j
    · subst x
      rw [Function.update_self]
      by_cases t : y = i
      · subst y; rw [l]; exact k.swap
      rw [e y t m.symm]; exact (b _ t m.symm).2
    rw [e x c g]
    by_cases t : y = i
    · subst y; rw [l]; exact (b _ c g).1.swap
    by_cases r : y = j
    · subst y; rw [Function.update_self]; exact (b _ c g).2.swap
    rw [e y t r]; exact s.sep m

variable [Fintype I]

def price (M : Finset (Finset V)) (f : I → Line G) := ∑ i, Line.cost M (f i)

structure Optimal (U : Finset V) (M : Finset (Finset V)) (a : I ↪ V)
    (f : I → Line G) : Prop extends Family U M a f where
  least : ∀ g : I → Line G, Family U M a g → price M f ≤ price M g

theorem minimize (s : Family U M a f) : ∃ g : I → Line G, Optimal U M a g := by
  let P (j : ℕ) := ∃ g : I → Line G, Family U M a g ∧ price M g = j
  have v : ∃ j, P j := ⟨_,f,s,rfl⟩
  obtain ⟨g,z,l⟩ := Nat.find_spec v
  exact ⟨g,z,fun h d => l.le.trans (Nat.find_min' v ⟨h,d,rfl⟩)⟩

theorem update_cost [DecidableEq I] (i : I) (p : Line G) (M : Finset (Finset V)) (f : I → Line G) :
    price M (Function.update f i p) + (f i).cost M = price M f + p.cost M := by
  have a := sum_erase_add univ (fun l => (Function.update f i p l).cost M) (mem_univ i)
  have b := sum_erase_add univ (fun l => (f l).cost M) (mem_univ i)
  have w : (∑ l ∈ univ.erase i, (Function.update f i p l).cost M) =
      ∑ l ∈ univ.erase i, (f l).cost M := sum_congr rfl fun _ h => by
    rw [Function.update_of_ne (mem_erase.mp h).1]
  unfold price
  rw [← a,← b,w,Function.update_self]
  omega

end GIE.Routes
