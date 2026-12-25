module

public import GIReduce.Algebra.Finite.Cost.Selector.Least
public import GIReduce.Algebra.Finite.Cost.Preimage.Visits

@[expose] public section

/-!
# Cover work in a field stage of the selector

The center preimage itself is already charged by the preimage policy.
Here the containment tests determine exactly whether the derived series
and the chief selection are run. A noncommuting chief section triggers
the compression of the next layer generators.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Selector

open PermutationProgram Solvable Subgroup
open scoped IsMulCommutative

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {N : Frame.{u,v} p P} {c : Capacity P} {h : ℕ} (e : Fits c N h)
    (X : N.Stage)

def branchUnits (d b : ℕ) := d*d*(d*d*2) + (d*d+d*d)*compressionRate d b
def afterUnits (d b g : ℕ) := subsetUnits d b + (chiefUnits d b g + branchUnits d b)
def fieldUnits (d b g : ℕ) :=
  centralUnits d b g (d*d) + (subsetUnits d b + (layerUnits d b + afterUnits d b g))

def afterChief (s : List N.G) (hs : s.length ≤ Fintype.card P * Fintype.card P) :
    Fee (branchUnits (Fintype.card P) c.b) := by
  let _ := N.coords.endomorphisms.decEq
  have ht := every_spec s (fun g _ => test_spec N s hs g)
  refine plus ⟨_,ht.bound.trans (Nat.mul_le_mul_right _ hs)⟩ ?_
  by_cases hc : N.commutingTest s
  · exact free _
  · have he := X.lenE
    rw [Nat.card_eq_fintype_card] at he
    refine ⟨_,(compress_spec N.π N.faithful N.points N.full e.points (X.e ++ s)).bound.trans
      (Nat.mul_le_mul_right _ ?_)⟩
    rw [List.length_append]
    exact Nat.add_le_add he hs

def afterLayer [IsDomain (N.algebra X.A)] (hn : 0 < N.dimension) (z : List N.G)
    [(listGroup z).Normal] (hz : z.length ≤ Fintype.card P * Fintype.card P)
    (ha : X.A < listGroup z) (hc : listGroup z ≤ X.C)
    (hd : ⁅listGroup z,listGroup z⁆ ≤ X.A) :
    Fee (afterUnits (Fintype.card P) c.b c.g) := by
  have := N.dimension_pos_iff.mp hn
  have := N.finite_algebra X.A
  have := N.algebra_commutes X.commutes
  have hA : X.A.Normal := X.normalA
  have he : X.A ≤ N.central (listGroup z) := X.layer.le.trans (commuteWith_flip hc)
  let t := N.centerList X.a z hd he
  have ht : listGroup t = listGroup z ⊓ N.central (listGroup z) := N.centerList_eq X.a z hd he
  have hl := N.centerList_length X.a z hd he
  have h₁ := X.lenA
  rw [Nat.card_eq_fintype_card] at hl h₁
  refine plus ⟨_,(subset_spec e h₁ hl).bound⟩ ?_
  by_cases hh : N.contains X.a t
  · have hL : Layer N.imageMap X.A (listGroup z) :=
      ⟨ha.le,he,by rw [← map_commutator]; exact Subgroup.map_mono hd,
        ht.ge.trans ((N.contains_iff _ _).mp hh)⟩
    have hi : X.A.relIndex (listGroup z) ≤ N.dimension^2 := by
      rw [N.dimension_eq]
      exact hL.degree (N.image_mem X.A)
    have hs := N.chief_length X.a z hi ha
    rw [Nat.card_eq_fintype_card] at hs
    exact plus ⟨_,(chief_spec X.a e h₁ z ha.le hz hi).bound⟩ (afterChief e X _ hs)
  · exact free _

def field [IsDomain (N.algebra X.A)] (hn : 0 < N.dimension) :
    Fee (fieldUnits (Fintype.card P) c.b c.g) := by
  have hA : X.A.Normal := X.normalA
  have hE : X.E.Normal := X.normalE
  have hC : X.C.Normal := N.central_normal X.E
  have hi := X.central_bound hn
  let z := N.centralList X.e
  have he : listGroup z = X.C := N.centralList_eq _ hi
  have hl : z.length ≤ Nat.card P * Nat.card P := N.compact_length _
  have h₁ := X.lenA
  have h₂ := X.lenE
  rw [Nat.card_eq_fintype_card] at hl h₁ h₂
  refine plus ⟨_,(central_spec e X.e h₂ hi).bound⟩ (plus ⟨_,(subset_spec e h₁ hl).bound⟩ ?_)
  by_cases ht : N.contains X.a z
  · exact free _
  · have : (listGroup z).Normal := he.symm ▸ hC
    have ht' : X.A < listGroup z := lt_of_le_not_ge (X.layer.central.trans he.ge)
      (fun h => ht ((N.contains_iff _ _).mpr h))
    have hd := N.layerRows_spec_of_le X.a z ht' X.residual
    have := hd.1
    have h₃ : (N.layerRows X.a z).length ≤ Nat.card P * Nat.card P := N.compact_length _
    rw [Nat.card_eq_fintype_card] at h₃
    exact plus ⟨_,(layer_spec X.a z e h₁ hl).bound⟩
      (afterLayer e X hn _ h₃ hd.2.1 (hd.2.2.1.trans he.le) hd.2.2.2)

def stage (hn : 0 < N.dimension) (X : N.Stage) : Fee (fieldUnits (Fintype.card P) c.b c.g) :=
  have := X.normalA
  N.inspectWith hn X.a X.commutes (fun _ => free _) (fun _ => field e X hn)

end GI.FiniteAlgebra.Dispatch.Cost.Selector
