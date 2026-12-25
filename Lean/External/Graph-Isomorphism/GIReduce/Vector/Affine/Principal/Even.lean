module

public import GIReduce.Vector.Affine.Principal.InnerAction

@[expose] public section

/-! # Exact alternating base of the large-layer coordinates -/

namespace GI.Vector.Affine

open Equiv

def evenBase (I : Type) (n : ℕ) : (I → alternatingGroup (Fin n)) →*
    Wreath (Perm (Fin n)) I where
  toFun t := ⟨fun i => (t i).val,1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem evenBase_injective (I : Type) (n : ℕ) : Function.Injective (evenBase I n) :=
  fun _ _ h => funext (fun i => Subtype.ext (congrFun (congrArg Wreath.base h) i))

theorem evenBase_single {I : Type} [DecidableEq I] {n : ℕ} (i : I)
    (x : alternatingGroup (Fin n)) :
    evenBase I n (Pi.mulSingle i x) = Wreath.singleMap _ _ i x.val := by
  refine Wreath.ext (funext fun j => ?_) rfl
  change ((Pi.mulSingle (M := fun _ => alternatingGroup (Fin n)) i x) j).val =
    Pi.mulSingle (M := fun _ => Perm (Fin n)) i x.val j
  by_cases h : j = i
  · subst j; rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h,Pi.mulSingle_eq_of_ne h]; rfl

def evenRead {I : Type} {n : ℕ} : (evenBase I n).range →* (I → alternatingGroup (Fin n)) where
  toFun x i := ⟨x.val.base i,by
    obtain ⟨g,hg⟩ := x.property
    rw [← hg]
    exact (g i).property⟩
  map_one' := rfl
  map_mul' x y := by
    have he : x.val.outer = 1 := by
      obtain ⟨g,hg⟩ := x.property
      rw [← hg]
      rfl
    exact funext fun i => Subtype.ext (by
      change (x.val*y.val).base i = x.val.base i * y.val.base i
      rw [Wreath.mul_base,he,inv_one,Perm.one_apply])

theorem evenRead_base {I : Type} {n : ℕ} (a : I → alternatingGroup (Fin n)) :
    evenRead ((evenBase I n).rangeRestrict a) = a := rfl

theorem base_evenRead {I : Type} {n : ℕ} (a : (evenBase I n).range) :
    evenBase I n (evenRead a) = a.val := by
  obtain ⟨x,rfl⟩ := (evenBase I n).rangeRestrict_surjective a
  rfl

end GI.Vector.Affine

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)

variable [DecidableEq P] (i : w.Index) (t : w.Natural i)

theorem even_image :
    w.U.map (w.coordinates i t.letters) = (evenBase w.Row t.n).range := by
  apply le_antisymm
  · apply map_le_iff_le_comap.mpr
    rw [← w.together]
    apply iSup_le
    intro j g hg
    let b := w.readFactor i j ⟨g,hg⟩
    refine ⟨Pi.mulSingle (w.index j) (t.model b),?_⟩
    rw [evenBase_single,← t.letters_inner]
    exact (w.coordinates_single i j t.letters ⟨g,hg⟩).symm
  · rintro _ ⟨a,rfl⟩
    change a ∈ (w.U.map (w.coordinates i t.letters)).comap (evenBase w.Row t.n)
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro j
    obtain ⟨k,rfl⟩ := w.index.surjective j
    obtain ⟨b,hb⟩ := t.model.surjective (a (w.index k))
    obtain ⟨g,hg⟩ := w.readFactor_onto i k b
    refine ⟨g.val,w.upper_le k g.property,?_⟩
    rw [w.coordinates_single i k t.letters g,hg,t.letters_inner,hb,evenBase_single]

end GI.Vector.Affine.Job.Seed
