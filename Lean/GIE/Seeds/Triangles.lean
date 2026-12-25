module

public import GIE.Seeds.Orbits

@[expose] public section

/-! # Counting all triangles of three prescribed pair colors -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

open GIE.Counting

def triangles (a : Triple n) := univ.filter (fun b : Triple n =>
  P.c b.1 b.2.1 = P.c a.1 a.2.1 ∧ P.c b.1 b.2.2 = P.c a.1 a.2.2 ∧
    P.c b.2.1 b.2.2 = P.c a.2.1 a.2.2)

def extensions (x y z u v : Fin n) := univ.filter (fun w =>
  P.c u w = P.c x z ∧ P.c v w = P.c y z)

theorem const (p : P.c u v = P.c x y) (z : Fin n) :
    (P.extensions x y z u v).card = (P.extensions x y z x y).card := by
  obtain ⟨f,g⟩ := P.coh.links p
  apply card_equiv f
  intro w
  simp only [extensions,mem_filter,mem_univ,true_and,(g w).1,P.coh.swap (g w).2]

theorem available (x y z : Fin n) : 0 < (P.extensions x y z x y).card :=
  card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩

theorem projection {I : Type} {A : Finset I} (f : I → Fin n × Fin n) (q : I → Fin n)
    (x y z : Fin n) (inj : ∀ a b, f a = f b → q a = q b → a = b)
    (onto : ∀ j k, ∃ i, f i = j ∧ q i = k)
    (test : ∀ i, i ∈ A ↔ P.c (f i).1 (f i).2 = P.c x y ∧
      P.c (f i).1 (q i) = P.c x z ∧ P.c (f i).2 (q i) = P.c y z) :
    Counting.Uniform A (P.pairs x y) f (P.extensions x y z x y).card := by
  refine ⟨fun i h => P.in_pairs.mpr ((test _).mp h).1,?_⟩
  intro p v
  have t := P.in_pairs.mp v
  rw [← P.const t z]
  apply recover q inj onto
  intro i u
  rw [test,u]
  simp only [extensions,mem_filter,mem_univ,true_and,t]

theorem reverse {x y u v : Fin n} : P.c x y = P.c u v ↔ P.c y x = P.c v u :=
  ⟨P.coh.swap,P.coh.swap⟩

variable {P} {k : ℕ} {a b : Triple n}

theorem Hinge.moved (h : P.Hinge k a) (u : b ∈ P.triangles a) : P.Hinge k b := by
  obtain ⟨l,r,s⟩ := (mem_filter.mp u).2
  exact ⟨h.long,h.across.transfer l.symm,h.front.transfer r.symm,h.back.transfer s.symm⟩

end Setup

end GIE.Seeds
