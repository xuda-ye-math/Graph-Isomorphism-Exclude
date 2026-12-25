module

public import GITheory.LogSquared.Classical.MatrixFourth
public import GITheory.LogSquared.Classical.Schur
public import GITheory.LogSquared.Classical.CatalogCover
public import GITheory.LogSquared.Classical.SpOddFlag
public import GITheory.LogSquared.Classical.SpEvenFlag
public import GITheory.LogSquared.Classical.SuFlag
public import CFSG.ClassicalGroups.Symplectic.Simple
public import CFSG.ClassicalGroups.Unitary.Simple
public import GIReduce.LogSquared.Classical.MatrixCharge
public import CFSG.LieType.Steinberg.CentralExt.PSpEvenMultiplier
public import CFSG.LieType.Steinberg.CentralExt.PSpMultiplier
public import CFSG.LieType.Steinberg.CentralExt.SpThree
public import CFSG.LieType.Steinberg.CentralExt.PSUMultiplier
public import CFSG.LieType.Steinberg.CentralExt.SUOddClosed
public import CFSG.LieType.Steinberg.CentralExt.UnitaryTwoMultiplier
public import CFSG.LieType.Steinberg.CentralExt.SUThreeField

@[expose] public section
open CFSG.LieType.Steinberg.CentralExt

/-!
# Central sections in the symplectic and unitary series

These declarations use the matrix groups in the classification catalogue.
For small fields we use the perfect-cover and coprime-kernel results
together. The target of every section statement may be infinite above
the finite matrix group.
-/

namespace GI.LogSquared.Classical.Twist.Data
open CFSG.Open
open scoped MatrixGroups

theorem sp_perfect {n : ℕ} {F : Type} [Field F] [Finite F] (hn : 4 ≤ n) :
    Group.IsPerfect (StatedSp n F) := by
  rw [CFSG.ClassicalGroups.Symplectic.statedSp_eq_GLSymplectic]
  have : 1 < Nat.card F := Finite.one_lt_card
  let _ := CFSG.ClassicalGroups.Symplectic.isPerfect_GLSymplecticFin F n
    (by by_cases h : 4 ≤ Nat.card F
        · exact Or.inl (Or.inr h)
        · right; omega)
  let e := TauCeti.GLSymplecticFin.mulEquivGLSymplectic n F
  exact Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective

theorem sp_two_section {n f : ℕ} {F : Type} [Field F] [Finite F] [CharP F 2]
    (hn : 4 ≤ n) (hf : 1 ≤ f) (hF : Nat.card F = 2^f) :
    CentralSections.{0} (StatedSp n F) := by
  let _ := sp_perfect (F := F) hn
  apply FiniteSections.upgrade
  intro E _ _ π hπ hcen
  exact CoverAssembly.exists_section_of_cover_and_coprime
    (QuotientGroup.mk'_surjective _) (scalar_kernel (StatedSp n F))
    (SpClosed.psp_two_cover_trivial hF hf (by omega) (by omega))
    SpClosed.sp_exists_section_of_coprime E π hπ hcen

theorem su_two_section {r : ℕ} {F : Type} [Field F] [Finite F] [CharP F 2]
    (hr : 4 ≤ r) (hF : Nat.card F = (2^1)^2) :
    CentralSections.{0} (StatedSU (2*r) (2^1) F) := by
  let _ := SUClosed.isPerfect_statedSU (p := 2) (f := 1) hF (n := 2*r) (by omega)
  apply FiniteSections.upgrade
  intro E _ _ π hπ hcen
  have even : Even (2*r) := ⟨r,by omega⟩
  have model := SUClosed.lieModel_psu_two hF (n := 2*r) (by omega)
  refine CoverAssembly.exists_section_of_cover_and_coprime (p := 2)
    (QuotientGroup.mk'_surjective _) (scalar_kernel (StatedSU (2*r) (2^1) F)) ?_
    (SUClosed.statedSU_exists_section_of_coprime (p := 2) (f := 1) hF even (by omega))
    E π hπ hcen
  intro P _ _ _ η hη hc h2
  exact (CFSG.LocalAnalysis.ComponentInitial.even_even_dimensional_unitary_prime_field_central_two_cover_trivial
    η hη hc h2 hr model).1

theorem small_power {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) (hq : p^f < 4) :
    f = 1 ∧ (p = 2 ∨ p = 3) := by
  have h := hp.two_le
  have h1 : f = 1 := by
    by_contra he
    have t := Nat.pow_le_pow_right hp.pos (show 2 ≤ f by omega)
    have t' := Nat.pow_le_pow_left h 2
    omega
  rw [h1,pow_one] at hq
  omega

theorem sp_sections {F : Type} [Field F] [Finite F] {p f n : ℕ} [hp : Fact p.Prime]
    [CharP F p] (hF : Nat.card F = p^f) (hf : 1 ≤ f) (hn : 4 ≤ n) :
    CentralSections.{0} (StatedSp n F) := by
  by_cases big : 5 ≤ Nat.card F
  · intro π ho hc
    exact SpClosed.sp_exists_section_of_central (n := n) (by omega) big ho hc
  by_cases even : p = 2
  · subst p
    exact sp_two_section hn hf hF
  have low : 3 ≤ p := by have := hp.out.two_le; omega
  have h1 : f = 1 := by
    by_contra he
    have t := Nat.pow_le_pow_right hp.out.pos (show 2 ≤ f by omega)
    have t' := Nat.pow_le_pow_left low 2
    omega
  rw [h1,pow_one] at hF
  have h3 : Nat.card F = 3 := by
    have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp.out
    omega
  intro π ho hc
  exact SpThree.sp_three_exists_section_of_central (n := n) h3 (by omega) ho hc

theorem su_sections {F : Type} [Field F] [Finite F] {p f n : ℕ} [hp : Fact p.Prime]
    [CharP F p] (hF : Nat.card F = (p^f)^2) (hf : 1 ≤ f) (hn : 8 ≤ n) :
    CentralSections.{0} (StatedSU n (p^f) F) := by
  let _ := SUClosed.isPerfect_statedSU (p := p) (f := f) (F := F) hF (n := n) (by omega)
  apply FiniteSections.upgrade
  intro E _ _ π ho hc
  by_cases he : Even n
  · by_cases big : 4 ≤ p^f
    · exact SUClosed.statedSU_exists_section_of_central (p := p) (f := f) hF he (by omega) big ho hc
    obtain ⟨rfl,h⟩ := small_power hp.out hf (by omega)
    rcases h with rfl|rfl
    · obtain ⟨r,hr⟩ := he
      have e : n = 2*r := by omega
      clear hr
      subst n
      exact su_two_section (F := F) (r := r) (by omega) hF π ho hc
    exact SUClosed.statedSU_three_exists_section_of_central hF he (by omega) ho hc
  have hne : (n,p^f) ≠ (3,2) := fun h => by have := congrArg Prod.fst h; simp at this; omega
  exact SUOdd.statedSU_odd_exists_section_of_central hF hf (by omega) he hne ho hc

theorem sp_cover {F : Type} [Field F] [Finite F] {p f n : ℕ} [hp : Fact p.Prime]
    [CharP F p] (hF : Nat.card F = p^f) (hf : 1 ≤ f) (hn : 4 ≤ n) :
    CatalogCover (StatedSp n F) := by
  refine ⟨sp_perfect hn, ?_, sp_sections hF hf hn⟩
  have : 1 < Nat.card F := Finite.one_lt_card
  apply CFSG.ClassicalGroups.Symplectic.isSimpleGroup_statedProj_statedSp F n (by omega)
  by_cases big : 4 ≤ Nat.card F
  · exact Or.inl (Or.inr big)
  right
  omega

theorem su_cover {F : Type} [Field F] [Finite F] {p f n : ℕ} [hp : Fact p.Prime]
    [CharP F p] (hF : Nat.card F = (p^f)^2) (hf : 1 ≤ f) (hn : 8 ≤ n) :
    CatalogCover (StatedSU n (p^f) F) := by
  refine ⟨SUClosed.isPerfect_statedSU hF (by omega), ?_, su_sections hF hf hn⟩
  apply CFSG.ClassicalGroups.Unitary.isSimpleGroup_statedProj_statedSU F p f hF n (by omega)
  intro e
  have := congrArg Prod.fst e
  simp at this
  omega

open GI.FiniteAlgebra Natural Module

variable {F E K X : Type} [Field F] [Fintype F] [Field E] [Field K] [Algebra E K]
    [IsAlgClosed K] [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {T : Type} [Group T] [IsSimpleGroup T] [Finite T] {J : Subgroup (MulAut T)}
    {p r n a : ℕ} [hp : Fact p.Prime] [CharP F p]

theorem sp_family [Fintype (StatedSp n F)] [DecidableEq (StatedSp n F)]
    (main : GI.CFSG) (hF : Nat.card F = p^r) (hr : 1 ≤ r) (hn : 10 ≤ n)
    (hpK : (p : K) ≠ 0) (ha : a ≤ 4)
    (flag : Ladder.{0} ((Fin n ⊕ Fin n) → F) p (p^r) a (MonoidHom.id (StatedSp n F)) (2*n))
    (f : StatedSp n F →* T) (hf : Function.Surjective f) (hJ : GI.Simple.inner T ≤ J)
    (Q : ProjectiveRight E J X) (hi : Absolute K Q (toInner f hJ)) (hd : 2 ≤ finrank E X)
    {table : List (StatedSp n F)} (hall : ∀ g, g ∈ table) :
    letI := sp_perfect (F := F) (n := n) (by omega)
    SearchSpans (reader (CentralSections.projective (sp_sections (n := n) hF hr (by omega)) Q (toInner f hJ)) hall)
      ((Fin n ⊕ Fin n) → F) ∧
    Nonempty (Family (dualAction (squareRight (squareRight Q)))
      ((finrank E X)^(772 + 8*GI.CFSG.Scale.outerPower))) := by
  let _ := sp_perfect (F := F) (n := n) (by omega)
  have hq : 0 < p^r := pow_pos hp.out.pos r
  refine matrix_family (StatedSp n F) main flag (sp_sections hF hr (by omega)) hpK
    hq ha (by omega) ?_ ?_ f hf hJ Q hi hd hall
  · rw [Fintype.card_sum,Fintype.card_fin,two_mul]
  rw [hF,sq]
  exact Nat.le_mul_of_pos_right _ hq

theorem sp_odd_family [Fintype (StatedSp n F)] [DecidableEq (StatedSp n F)]
    (main : GI.CFSG) (hF : Nat.card F = p^r) (hr : 1 ≤ r) (hn : 10 ≤ n)
    (hpK : (p : K) ≠ 0) (h2 : (2 : F) ≠ 0)
    (f : StatedSp n F →* T) (hf : Function.Surjective f) (hJ : GI.Simple.inner T ≤ J)
    (Q : ProjectiveRight E J X) (hi : Absolute K Q (toInner f hJ)) (hd : 2 ≤ finrank E X)
    {table : List (StatedSp n F)} (hall : ∀ g, g ∈ table) :
    letI := sp_perfect (F := F) (n := n) (by omega)
    SearchSpans (reader (CentralSections.projective (sp_sections (n := n) hF hr (by omega)) Q (toInner f hJ)) hall)
      ((Fin n ⊕ Fin n) → F) ∧
    Nonempty (Family (dualAction (squareRight (squareRight Q)))
      ((finrank E X)^(772 + 8*GI.CFSG.Scale.outerPower))) :=
  sp_family main hF hr hn hpK (by decide : 2 ≤ 4)
    (Symplectic.odd_ladder (fun j hj => sp_cover hF hr (by omega)) hF h2 (by omega))
    f hf hJ Q hi hd hall

theorem symplectic_family [Fintype (StatedSp n F)] [DecidableEq (StatedSp n F)]
    (main : GI.CFSG) (hF : Nat.card F = p^r) (hr : 1 ≤ r) (hn : 10 ≤ n)
    (hpK : (p : K) ≠ 0)
    (f : StatedSp n F →* T) (hf : Function.Surjective f) (hJ : GI.Simple.inner T ≤ J)
    (Q : ProjectiveRight E J X) (hi : Absolute K Q (toInner f hJ)) (hd : 2 ≤ finrank E X)
    {table : List (StatedSp n F)} (hall : ∀ g, g ∈ table) :
    letI := sp_perfect (F := F) (n := n) (by omega)
    SearchSpans (reader (CentralSections.projective (sp_sections (n := n) hF hr (by omega)) Q (toInner f hJ)) hall)
      ((Fin n ⊕ Fin n) → F) ∧
    Nonempty (Family (dualAction (squareRight (squareRight Q)))
      ((finrank E X)^(772 + 8*GI.CFSG.Scale.outerPower))) := by
  by_cases he : p = 2
  · subst p
    exact sp_family main hF hr hn hpK (by decide : 4 ≤ 4)
      (Symplectic.even_ladder (fun j hj => sp_cover hF hr (by omega)) hF (by omega))
      f hf hJ Q hi hd hall
  have h2 : (2 : F) ≠ 0 := by
    intro hm
    have hdv := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using hm)
    exact he (Nat.prime_two.eq_one_or_self_of_dvd p hdv |>.resolve_left hp.out.ne_one)
  exact sp_odd_family main hF hr hn hpK h2 f hf hJ Q hi hd hall

theorem su_family [Fintype (StatedSU n (p^r) F)] [DecidableEq (StatedSU n (p^r) F)]
    (main : GI.CFSG) (hF : Nat.card F = (p^r)^2) (hr : 1 ≤ r) (hn : 20 ≤ n)
    (hpK : (p : K) ≠ 0)
    (f : StatedSU n (p^r) F →* T) (hf : Function.Surjective f) (hJ : GI.Simple.inner T ≤ J)
    (Q : ProjectiveRight E J X) (hi : Absolute K Q (toInner f hJ)) (hd : 2 ≤ finrank E X)
    {table : List (StatedSU n (p^r) F)} (hall : ∀ g, g ∈ table) :
    letI := SUClosed.isPerfect_statedSU (n := n) hF (by omega)
    SearchSpans (reader (CentralSections.projective (su_sections (n := n) hF hr (by omega)) Q (toInner f hJ)) hall)
      (Fin n → F) ∧
    Nonempty (Family (dualAction (squareRight (squareRight Q)))
      ((finrank E X)^(772 + 8*GI.CFSG.Scale.outerPower))) := by
  let _ := SUClosed.isPerfect_statedSU (n := n) hF (by omega)
  have flag := Unitary.ladder (fun j hj => su_cover (n := j) hF hr (by omega)) hF hr
    (show 16 ≤ n by omega)
  exact matrix_family (StatedSU n (p^r) F) main flag (su_sections hF hr (by omega))
    hpK (pow_pos hp.out.pos r) (by decide) hn (Fintype.card_fin n) hF.le f hf hJ Q hi hd hall

variable [DecidableEq E] [DecidableEq F]

theorem symplectic_list [Fintype (StatedSp n F)] [DecidableEq (StatedSp n F)]
    (main : GI.CFSG) (hF : Nat.card F = p^r) (hr : 1 ≤ r) (hn : 10 ≤ n)
    (hpK : (p : K) ≠ 0)
    (f : StatedSp n F →* T) (hf : Function.Surjective f) (hJ : GI.Simple.inner T ≤ J)
    (Q : ProjectiveRight E J X) (hi : Absolute K Q (toInner f hJ)) (hd : 2 ≤ finrank E X)
    {table : List (StatedSp n F)} (hall : ∀ g, g ∈ table) :
    letI := sp_perfect (F := F) (n := n) (by omega)
    Lists (A := (Fin n ⊕ Fin n) → F)
      (reader (CentralSections.projective (sp_sections (n := n) hF hr (by omega)) Q (toInner f hJ)) hall) Q table ∧
    Counts (A := (Fin n ⊕ Fin n) → F)
      (reader (CentralSections.projective (sp_sections (n := n) hF hr (by omega)) Q (toInner f hJ)) hall) Q table := by
  let _ := sp_perfect (F := F) (n := n) (by omega)
  have hq : 0 < p^r := pow_pos hp.out.pos r
  have hc : Nat.card F ≤ (p^r)^2 := by
    rw [hF,sq]
    exact Nat.le_mul_of_pos_right _ hq
  have hdim : Fintype.card (Fin n ⊕ Fin n) = 2*n := by simp [two_mul]
  have cover (j : ℕ) (hj : 8 ≤ j) : CatalogCover (StatedSp j F) :=
    sp_cover hF hr (by omega)
  have flag : ∃ a, a ≤ 4 ∧
      Ladder.{0} ((Fin n ⊕ Fin n) → F) p (p^r) a (MonoidHom.id (StatedSp n F)) (2*n) := by
    by_cases he : p = 2
    · subst p
      exact ⟨4,le_rfl,Symplectic.even_ladder cover hF (by omega)⟩
    have h2 : (2 : F) ≠ 0 := by
      intro hm
      have hdv := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using hm)
      exact he ((Nat.prime_two.eq_one_or_self_of_dvd p hdv).resolve_left hp.out.ne_one)
    exact ⟨2,by decide,Symplectic.odd_ladder cover hF h2 (by omega)⟩
  obtain ⟨a,ha,hflag⟩ := flag
  constructor
  · intro u hu v hv forms hforms gens hg
    exact matrix_list (StatedSp n F) main hflag (sp_sections hF hr (by omega)) hpK hq ha
      (by omega) hdim hc f hf hJ Q hi hd hall hu hv hforms hg
  intro u hu hlen v hv forms hforms gens hg
  exact matrix_counts (StatedSp n F) main hflag (sp_sections hF hr (by omega)) hpK hq ha
    (by omega) hdim hc f hf hJ Q hi hd hall hu hlen hv hforms hg

theorem su_list [Fintype (StatedSU n (p^r) F)] [DecidableEq (StatedSU n (p^r) F)]
    (main : GI.CFSG) (hF : Nat.card F = (p^r)^2) (hr : 1 ≤ r) (hn : 20 ≤ n)
    (hpK : (p : K) ≠ 0)
    (f : StatedSU n (p^r) F →* T) (hf : Function.Surjective f) (hJ : GI.Simple.inner T ≤ J)
    (Q : ProjectiveRight E J X) (hi : Absolute K Q (toInner f hJ)) (hd : 2 ≤ finrank E X)
    {table : List (StatedSU n (p^r) F)} (hall : ∀ g, g ∈ table) :
    letI := SUClosed.isPerfect_statedSU (n := n) hF (by omega)
    Lists (A := Fin n → F)
      (reader (CentralSections.projective (su_sections (n := n) hF hr (by omega)) Q (toInner f hJ)) hall) Q table ∧
    Counts (A := Fin n → F)
      (reader (CentralSections.projective (su_sections (n := n) hF hr (by omega)) Q (toInner f hJ)) hall) Q table := by
  let _ := SUClosed.isPerfect_statedSU (n := n) hF (by omega)
  have flag := Unitary.ladder (fun j hj => su_cover (n := j) hF hr (by omega)) hF hr
    (show 16 ≤ n by omega)
  constructor
  · intro u hu v hv forms hforms gens hg
    exact matrix_list (StatedSU n (p^r) F) main flag (su_sections hF hr (by omega))
      hpK (pow_pos hp.out.pos r) (by decide) hn (Fintype.card_fin n) hF.le f hf hJ Q hi hd hall hu hv hforms hg
  intro u hu hlen v hv forms hforms gens hg
  exact matrix_counts (StatedSU n (p^r) F) main flag (su_sections hF hr (by omega))
    hpK (pow_pos hp.out.pos r) (by decide) hn (Fintype.card_fin n) hF.le f hf hJ Q hi hd hall hu hlen hv hforms hg

theorem symplectic_fourth [Fintype (StatedSp n F)] [DecidableEq (StatedSp n F)]
    (main : GI.CFSG) (hF : Nat.card F = p^r) (hr : 1 ≤ r) (hn : 10 ≤ n)
    (hpK : (p : K) ≠ 0)
    (f : StatedSp n F →* T) (hf : Function.Surjective f) (hJ : GI.Simple.inner T ≤ J)
    (Q : ProjectiveRight E J X) (hi : Absolute K Q (toInner f hJ)) (hd : 2 ≤ finrank E X)
    {table : List (StatedSp n F)} (hall : ∀ g, g ∈ table) :
    letI := sp_perfect (F := F) (n := n) (by omega)
    FourthLists (A := (Fin n ⊕ Fin n) → F)
      (reader (CentralSections.projective (sp_sections (n := n) hF hr (by omega)) Q (toInner f hJ)) hall) Q table := by
  let _ := sp_perfect (F := F) (n := n) (by omega)
  intro u hu v hv forms hfms gens hg
  exact from_fixed Q ((symplectic_list main hF hr hn hpK f hf hJ Q hi hd hall).1 hu hv hfms hg)

theorem su_fourth [Fintype (StatedSU n (p^r) F)] [DecidableEq (StatedSU n (p^r) F)]
    (main : GI.CFSG) (hF : Nat.card F = (p^r)^2) (hr : 1 ≤ r) (hn : 20 ≤ n)
    (hpK : (p : K) ≠ 0)
    (f : StatedSU n (p^r) F →* T) (hf : Function.Surjective f) (hJ : GI.Simple.inner T ≤ J)
    (Q : ProjectiveRight E J X) (hi : Absolute K Q (toInner f hJ)) (hd : 2 ≤ finrank E X)
    {table : List (StatedSU n (p^r) F)} (hall : ∀ g, g ∈ table) :
    letI := SUClosed.isPerfect_statedSU (n := n) hF (by omega)
    FourthLists (A := Fin n → F)
      (reader (CentralSections.projective (su_sections (n := n) hF hr (by omega)) Q (toInner f hJ)) hall) Q table := by
  let _ := SUClosed.isPerfect_statedSU (n := n) hF (by omega)
  intro u hu v hv forms hfms gens hg
  exact from_fixed Q ((su_list main hF hr hn hpK f hf hJ Q hi hd hall).1 hu hv hfms hg)

end GI.LogSquared.Classical.Twist.Data
