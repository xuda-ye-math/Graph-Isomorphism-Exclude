module

public import GITheory.Group.LinearRoot.Centralizer

@[expose] public section

/-!
# An intrinsic description of elementary matrices in PSL

A Sylow subgroup containing the elementary Heisenberg subgroup has
nontrivial center inside the corner root subgroup. Sylow conjugacy
therefore bounds the orbit of one nonidentity root element under
all automorphisms. A third coordinate makes every nonzero coefficient
conjugate to that one.
-/

namespace GI.LinearRoot

open Matrix Matrix.SpecialLinearGroup

theorem sylow_orbit {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (A : Subgroup G) (hA : IsPGroup p A) (hn : ∃ x ∈ A, x ≠ 1) :
    ∃ z : G, z ≠ 1 ∧ (∀ x ∈ A, Commute z x) ∧
      ∀ e : MulAut G, ∃ t : G, ∀ x ∈ A, Commute (t * e z * t⁻¹) x := by
  obtain ⟨P,hP⟩ := hA.exists_le_sylow
  obtain ⟨x,hx,hx'⟩ := hn
  let K : Subgroup G := P
  let : Nontrivial K := K.nontrivial_iff_exists_ne_one.mpr ⟨x,hP hx,hx'⟩
  let : Nontrivial (Subgroup.center K) := P.isPGroup.center_nontrivial
  obtain ⟨z,hz,hz'⟩ := (Subgroup.center K).nontrivial_iff_exists_ne_one.mp inferInstance
  have hc (x : G) (h : x ∈ K) : Commute z.val x :=
    (congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨x,h⟩)).symm
  refine ⟨z.val,fun he => hz' (Subtype.ext he),fun a ha => hc a (hP ha),fun e => ?_⟩
  let Q := Sylow.mapSurjective (f := e.toMonoidHom) e.surjective P
  obtain ⟨t,ht⟩ := MulAction.exists_smul_eq G Q P
  have he : K.map ((MulAut.conj t).toMonoidHom.comp e.toMonoidHom) = K := by
    have hv := congrArg (fun R : Sylow p G => (R : Subgroup G)) ht
    change (K.map e.toMonoidHom).map (MulAut.conj t).toMonoidHom = K at hv
    rw [Subgroup.map_map] at hv
    exact hv
  refine ⟨t,fun a ha => ?_⟩
  have hm := hP ha
  change a ∈ K at hm
  rw [← he] at hm
  obtain ⟨b,hb,rfl⟩ := hm
  exact (hc b hb).map ((MulAut.conj t).toMonoidHom.comp e.toMonoidHom)

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
variable {i j k : ι}

local notation "u" => SpecialLinearGroup.transvection
local notation "π" => proj ι F

theorem root_orbit [Finite F] (hij : i ≠ j) :
    ∃ a : F, a ≠ 0 ∧ ∀ e : MulAut (ProjectiveSpecialLinearGroup ι F),
      ∃ t : ProjectiveSpecialLinearGroup ι F, ∃ b : F,
        t * e (π (u hij a)) * t⁻¹ = π (u hij b) := by
  let p := ringChar F
  let : CharP F p := ringChar.charP _
  let : NeZero p := ⟨CharP.char_ne_zero_of_finite F _⟩
  let : Fact p.Prime := CharP.char_is_prime_of_pos F _
  let H := Subgroup.closure (colRoots (F := F) j) ⊔ Subgroup.closure (rowRoots i)
  let A := H.map π
  have hp : IsPGroup p A := (heisenberg (p := p) hij).map π
  have hr (k : ι) (h : i ≠ k) : π (u h (1 : F)) ∈ A :=
    ⟨_,le_sup_right (a := Subgroup.closure (colRoots j))
      (Subgroup.subset_closure ⟨k,h,1,rfl⟩),rfl⟩
  have hc (k : ι) (h : k ≠ j) : π (u h (1 : F)) ∈ A :=
    ⟨_,le_sup_left (b := Subgroup.closure (rowRoots i))
      (Subgroup.subset_closure ⟨k,h,1,rfl⟩),rfl⟩
  have hn : π (u hij (1 : F)) ≠ 1 := by
    intro h
    exact one_ne_zero (survives hij _ ((QuotientGroup.eq_one_iff _).mp h))
  obtain ⟨z,hz,hc',he⟩ := sylow_orbit A hp ⟨_,hr _ hij,hn⟩
  have aux (x : ProjectiveSpecialLinearGroup ι F) (hx : ∀ g ∈ A, Commute x g) :
      ∃ a : F, x = π (u hij a) :=
    centralizer x hij (fun k h => hx _ (hr k h)) (fun k h => hx _ (hc k h))
  obtain ⟨a,ha⟩ := aux z hc'
  refine ⟨a,fun h => hz (by rw [ha,h,transvection_coeff_zero,map_one]),fun e => ?_⟩
  obtain ⟨t,ht⟩ := he e
  exact ⟨t,ha ▸ aux _ ht⟩

theorem adjust (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ g : SpecialLinearGroup ι F, g * u hij a * g⁻¹ = u hij b := by
  let c : Fˣ := Units.mk0 (b/a) (div_ne_zero hb ha)
  refine ⟨diag hik c,mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply eq_of_apply
  intro v l
  rw [mul_smul,mul_smul,diag_apply,root_apply,root_apply,diag_apply,diag_apply]
  by_cases h : l = i
  · subst l
    simp [hij.symm,hjk,c]
    field_simp
  · simp [h]

theorem preserve [Finite F] (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : F) (e : MulAut (ProjectiveSpecialLinearGroup ι F)) :
    ∃ t : ProjectiveSpecialLinearGroup ι F, ∃ b : F,
      t * e (π (u hij a)) * t⁻¹ = π (u hij b) := by
  by_cases h : a = 0
  · exact ⟨1,0,by simp [h]⟩
  obtain ⟨c,hc,he⟩ := root_orbit (F := F) hij
  obtain ⟨g,hg⟩ := adjust hij hik hjk c a hc h
  have hv : MulAut.conj (π g) (π (u hij c)) = π (u hij a) := by
    rw [MulAut.conj_apply,← map_inv, ← map_mul,← map_mul,hg]
  obtain ⟨t,b,ht⟩ := he (e * MulAut.conj (π g))
  refine ⟨t,b,?_⟩
  rw [← hv]
  exact ht

end GI.LinearRoot
