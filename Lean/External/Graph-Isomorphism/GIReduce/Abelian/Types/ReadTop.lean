module

public import GIReduce.Abelian.Preliminary.Dialogue
public import GITheory.Bound.Intersection.ComputedLifts

@[expose] public section

/-!
# Reading the top from the chart with paired sifting

On the graph of the two projections, agreement on all chart points
determines the top. The original synchronized group needs no faithful
representation and the denoted linear quotient is never enumerated.
-/

namespace GI.Abelian.Types.ChartAnswer

open GI.Abelian.Preliminary GI.Faithful

variable {U Q : Type*} [Group U] [Group Q] {m n : ℕ}
    (π : U →* Q) (φ : U →* Equiv.Perm (Fin n)) (hk : φ.ker ≤ π.ker)
    (s : List U) (hs : listGroup s = ⊤)
    (u : Q →* Equiv.Perm (Fin m)) (hu : Function.Injective u)

def pairs := s.map (π.prod φ.rangeRestrict)

theorem pairs_length : (pairs π φ s).length = s.length := List.length_map _

include hs in
theorem pairs_eq : listGroup (pairs π φ s) =
    equalPairs (MonoidHom.id Q) (chartDenote π φ hk) := by
  rw [pairs,listGroup_map,hs,Subgroup.map_top]
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    exact (chartDenote_apply π φ hk a).symm
  · rintro ⟨a,b⟩ h
    obtain ⟨x,rfl⟩ := φ.rangeRestrict_surjective b
    exact ⟨x,Prod.ext ((chartDenote_apply π φ hk x).symm.trans (Eq.symm h)) rfl⟩

def read (z : φ.range) :=
  Paired.lift (RightAction.ofPerm u) (RightAction.ofPerm φ.range.subtype)
    (List.finRange m) (List.finRange n) (pairs π φ s) z

include hs hu in
theorem read_eq (z : φ.range) : read π φ s u z = chartDenote π φ hk z := by
  have h₁ : Function.Injective (RightAction.ofPerm u).toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact hu
  exact Paired.lift_correct _ _ _ _ List.mem_finRange List.mem_finRange h₁
    (chartDomain φ.range).faithful _ (pairs_eq π φ hk s hs) z ⟨_,rfl⟩

def readTop : φ.range →* Q where
  toFun := read π φ s u
  map_one' := (read_eq π φ hk s hs u hu _).trans (map_one _)
  map_mul' a b := by rw [read_eq π φ hk s hs u hu,read_eq π φ hk s hs u hu,
    read_eq π φ hk s hs u hu,map_mul]

theorem readTop_apply (a : U) :
    readTop π φ hk s hs u hu (φ.rangeRestrict a) = π a :=
  (read_eq π φ hk s hs u hu _).trans (chartDenote_apply π φ hk a)

theorem top_comp {G : Type*} [Group G] (q : U →* G) (hq : φ.ker ≤ q.ker)
    (t : G →* Q) (he : π = t.comp q) :
    readTop π φ hk s hs u hu = t.comp (chartDenote q φ hq) := by
  apply MonoidHom.ext
  intro z
  obtain ⟨a,rfl⟩ := φ.rangeRestrict_surjective z
  rw [readTop_apply,MonoidHom.comp_apply,chartDenote_apply,he]
  rfl

def lifts (a : Request φ.range) : Lifts (readTop π φ hk s hs u hu) a.left :=
  Lifts.compute φ.range.subtype u φ.range.subtype_injective hu _ a.first

theorem kernel_bound (a : Request φ.range) :
    (lifts π φ hk s hs u hu a).kernel.length ≤ a.first.length + (m+n)*(n+m) :=
  Lifts.kernelList_length φ.range.subtype u φ.range.subtype_injective _ a.first

end GI.Abelian.Types.ChartAnswer
