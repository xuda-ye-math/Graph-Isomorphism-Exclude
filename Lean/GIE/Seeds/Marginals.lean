module

public import GIE.Seeds.Triangles

@[expose] public section

/-! # Projection of the triangle counts to each of the three ordered pairs -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

abbrev xy (a : Triple n) := (a.1,a.2.1)
abbrev xz (a : Triple n) := (a.1,a.2.2)
abbrev yz (a : Triple n) := (a.2.1,a.2.2)

theorem endpoints (a : Triple n) :
    Counting.Uniform (P.triangles a) (P.pairs a.1 a.2.1) xy
      (P.extensions a.1 a.2.1 a.2.2 a.1 a.2.1).card := by
  apply P.projection xy pivot
  · exact fun _ _ e v => Prod.ext (Prod.mk.inj e).1 (Prod.ext (Prod.mk.inj e).2 v)
  · exact fun j k => ⟨(j.1,j.2,k),rfl,rfl⟩
  · simp [triangles,pivot]

theorem startPivot (a : Triple n) :
    Counting.Uniform (P.triangles a) (P.pairs a.1 (pivot a)) xz
      (P.extensions a.1 a.2.2 a.2.1 a.1 a.2.2).card := by
  apply P.projection xz (fun b => b.2.1)
  · exact fun _ _ e v => Prod.ext (Prod.mk.inj e).1 (Prod.ext v (Prod.mk.inj e).2)
  · exact fun j k => ⟨(j.1,k,j.2),rfl,rfl⟩
  · intro b
    simp only [triangles,pivot,mem_filter,mem_univ,true_and]
    rw [P.reverse (x := b.2.2) (y := b.2.1)]
    exact and_left_comm

theorem endPivot (a : Triple n) :
    Counting.Uniform (P.triangles a) (P.pairs a.2.1 (pivot a)) yz
      (P.extensions a.2.1 a.2.2 a.1 a.2.1 a.2.2).card := by
  apply P.projection yz Prod.fst
  · exact fun _ _ e v => Prod.ext v e
  · exact fun j k => ⟨(k,j),rfl,rfl⟩
  · intro b
    simp only [triangles,pivot,mem_filter,mem_univ,true_and]
    rw [P.reverse (x := b.2.1) (y := b.1),P.reverse (x := b.2.2) (y := b.1)]
    exact (and_assoc.symm.trans and_comm)

end Setup

end GIE.Seeds
