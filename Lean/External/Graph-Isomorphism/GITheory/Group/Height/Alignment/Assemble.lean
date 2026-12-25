module

public import GITheory.Group.Height.Alignment.Diagonal

@[expose] public section

/-!
# Simultaneous lifts on all selected classes

The pairwise main conditions suffice. For each selected class lift one
value on a representative. The common kernels fix the main values of
that lift on the whole class. Its residual values vanish everywhere.
-/

namespace GI.Height.Alignment.Links

open Subgroup

variable {K I : Type} [Group K] {A : I → Type} [∀ i, Group (A i)] (L : Links K A)

def original : Subgroup (∀ i, A i) := (MonoidHom.pi L.row).range

def expanded : Subgroup (∀ i, A i) where
  carrier := {v | ∀ i, L.Selected i → ∀ j, (L.main i).ker = (L.main j).ker →
    ∃ x, L.main i x = mainMap (L.W i) (v i) ∧ L.main j x = mainMap (L.W j) (v j)}
  one_mem' _ _ _ _ := ⟨1,by simp,by simp⟩
  mul_mem' := by
    intro v w hv hw i hi j he
    obtain ⟨x,hx,hx'⟩ := hv i hi j he
    obtain ⟨y,hy,hy'⟩ := hw i hi j he
    exact ⟨x*y,by rw [map_mul,hx,hy,← map_mul]; rfl,by rw [map_mul,hx',hy',← map_mul]; rfl⟩
  inv_mem' := by
    intro v hv i hi j he
    obtain ⟨x,hx,hx'⟩ := hv i hi j he
    exact ⟨x⁻¹,by rw [map_inv,hx,← map_inv]; rfl,by rw [map_inv,hx',← map_inv]; rfl⟩

theorem original_le : L.original ≤ L.expanded := by
  rintro _ ⟨x,rfl⟩ i _ j _
  exact ⟨x,rfl,rfl⟩

def denominator : Subgroup (∀ i, A i) where
  carrier := {v | (∀ i, v i ∈ L.W i) ∧ ∀ i, ¬ L.Selected i → v i = 1}
  one_mem' := ⟨fun i => (L.W i).one_mem,fun _ _ => rfl⟩
  mul_mem' {v w} hv hw := ⟨fun i => (L.W i).mul_mem (hv.1 i) (hw.1 i),
    fun i hi => by rw [Pi.mul_apply,hv.2 i hi,hw.2 i hi,mul_one]⟩
  inv_mem' {v} hv := ⟨fun i => (L.W i).inv_mem (hv.1 i),
    fun i hi => by rw [Pi.inv_apply,hv.2 i hi,inv_one]⟩

instance denominator_normal : L.denominator.Normal := by
  constructor
  intro v hv g
  exact ⟨fun i => (L.block i).normal.conj_mem _ (hv.1 i) (g i),fun i hi => by
    rw [Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,hv.2 i hi,mul_one,mul_inv_cancel]⟩

variable {L} {v : ∀ i, A i} {i j : I}

theorem agree (he : (L.main i).ker = (L.main j).ker)
    (x y : K) (h : L.main i x = L.main i y) : L.main j x = L.main j y := by
  rwa [← mul_inv_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,← he,
    MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]

variable [Finite I]

theorem single_class (hv : v ∈ L.expanded) (hd : v ∈ L.denominator) (i : I) :
    ∃ x : K, (∀ j, (L.main i).ker = (L.main j).ker → L.row j x = v j) ∧
      ∀ j, (L.main i).ker ≠ (L.main j).ker → L.row j x = 1 := by
  by_cases hi : L.Selected i
  · obtain ⟨x,hx,hp,ho⟩ := hi.lift ⟨v i,hd.1 i⟩
    refine ⟨x,?_,fun j hj => ho j (Ne.symm hj)⟩
    intro j he
    obtain ⟨y,hy,hy'⟩ := hv i hi j he
    have hm := (agree he x y ((congrArg (mainMap (L.W i)) hx).trans hy.symm)).trans hy'
    have hh : L.row j x * (v j)⁻¹ ∈ L.W j := (L.W j).mul_mem (hp j) ((L.W j).inv_mem (hd.1 j))
    apply mul_inv_eq_one.mp
    apply Alignment.joint (L.block j).centerless
    · rw [map_mul,map_inv,← hm]
      exact mul_inv_cancel _
    exact (QuotientGroup.eq_one_iff _).mpr hh
  exact ⟨1,fun j he => (map_one _).trans
    (hd.2 j (fun hj => hi (hj.transfer he.symm))).symm,fun j _ => map_one _⟩

private def reaches (L : Links K A) (s : Finset I) (j : I) : Prop :=
  ∃ i ∈ s, (L.main i).ker = (L.main j).ker

private theorem partial_lift (hv : v ∈ L.expanded) (hd : v ∈ L.denominator) (s : Finset I) :
    ∃ x : K, (∀ j, L.reaches s j → L.row j x = v j) ∧
      ∀ j, ¬ L.reaches s j → L.row j x = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,fun j h => by simp [reaches] at h,fun _ _ => map_one _⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx,hx'⟩ := ih
    have h (j : I) : L.reaches (insert i s) j ↔
        (L.main i).ker = (L.main j).ker ∨ L.reaches s j := by
      simp [reaches]
    by_cases hi : L.reaches s i
    · have hs (j : I) : L.reaches (insert i s) j ↔ L.reaches s j := by
        obtain ⟨k,hk,he⟩ := hi
        rw [h]
        exact or_iff_right_of_imp fun he' => ⟨k,hk,he.trans he'⟩
      exact ⟨x,fun j hj => hx j ((hs j).mp hj),fun j hj => hx' j (mt (hs j).mpr hj)⟩
    obtain ⟨y,hy,hy'⟩ := single_class hv hd i
    refine ⟨y*x,?_,?_⟩
    · intro j hj
      rw [map_mul]
      by_cases he : (L.main i).ker = (L.main j).ker
      · have hn : ¬ L.reaches s j := by
          rintro ⟨k,hk,hk'⟩
          exact hi ⟨k,hk,hk'.trans he.symm⟩
        rw [hy j he,hx' j hn,mul_one]
      rw [hy' j he,hx j (((h j).mp hj).resolve_left he),one_mul]
    intro j hj
    rw [h,not_or] at hj
    rw [map_mul,hy' j hj.1,hx' j hj.2,mul_one]

theorem assemble (hv : v ∈ L.expanded) (hd : v ∈ L.denominator) :
    ∃ x : K, ∀ i, L.row i x = v i := by
  let := Fintype.ofFinite I
  obtain ⟨x,hx,_⟩ := partial_lift hv hd Finset.univ
  exact ⟨x,fun i => hx i ⟨i,Finset.mem_univ _,rfl⟩⟩

theorem intersection (L : Links K A) :
    L.expanded ⊓ L.denominator = L.original ⊓ L.denominator := by
  refine le_antisymm ?_ (inf_le_inf_right _ L.original_le)
  rintro v ⟨hv,hd⟩
  obtain ⟨x,hx⟩ := assemble hv hd
  exact ⟨⟨x,funext hx⟩,hd⟩

theorem restore (hv : v ∈ L.expanded) :
    QuotientGroup.mk' L.denominator v ∈ L.original.map (QuotientGroup.mk' L.denominator) ↔
      v ∈ L.original := by
  refine ⟨?_,mem_map_of_mem _⟩
  rintro ⟨w,hw,he⟩
  have hd : v*w⁻¹ ∈ L.denominator := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' L.denominator _ = 1
    rw [map_mul,map_inv,he,mul_inv_cancel]
  have hp : v*w⁻¹ ∈ L.expanded ⊓ L.denominator :=
    ⟨L.expanded.mul_mem hv (L.expanded.inv_mem (L.original_le hw)),hd⟩
  rw [L.intersection] at hp
  simpa using L.original.mul_mem hp.1 hw

end GI.Height.Alignment.Links
