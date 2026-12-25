module

public import GIReduce.Algebra.Finite.Smooth

@[expose] public section

/-!
# Building a generator of the scalar image

For each small prime, select an input image of maximal primary order and
raise the corresponding pair to the complementary part of the factorial.
The product of these lifts has image order equal to the image exponent.
The exponent is also computed directly from the small-prime search.
-/

namespace GI.FiniteAlgebra.Transport

variable {A : Type*} [One A]

def selectMax (score : A → ℕ) : List A → A
  | [] => 1
  | z :: zs =>
    let best := selectMax score zs
    if score best ≤ score z then z else best

theorem selectMax_mem (score : A → ℕ) (zs : List A) :
    selectMax score zs = 1 ∨ selectMax score zs ∈ zs := by
  induction zs with
  | nil => exact Or.inl rfl
  | cons z zs ih =>
    simp only [selectMax]
    split
    · exact Or.inr List.mem_cons_self
    · exact ih.imp_right (List.mem_cons_of_mem _)

theorem selectMax_le (score : A → ℕ) (zs : List A) (z : A) (hz : z ∈ zs) :
    score z ≤ score (selectMax score zs) := by
  induction zs with
  | nil => exact (List.not_mem_nil hz).elim
  | cons a zs ih =>
    simp only [selectMax]
    rcases List.mem_cons.mp hz with rfl | hz
    · split <;> omega
    · have := ih hz
      split <;> omega

variable {G H : Type*} [Group G] [CommGroup H] [DecidableEq H]

def bestPair (N : ℕ) (ps : List (G × H)) (r : ℕ) :=
  selectMax (fun z => height r N z.2) ps

def part (N : ℕ) (ps : List (G × H)) (r : ℕ) : G × H :=
  let z := bestPair N ps r
  (z.1 ^ complementAt r N, z.2 ^ complementAt r N)

def primarySize (N : ℕ) (ps : List (G × H)) (r : ℕ) :=
  r ^ height r N (bestPair N ps r).2

def imagePair (s : ℕ) (ps : List (G × H)) : G × H :=
  ((smallPrimes s).map (part s.factorial ps)).prod

def imageOrder (s : ℕ) (ps : List (G × H)) :=
  ((smallPrimes s).map (primarySize s.factorial ps)).prod

variable (s : ℕ) (ps : List (G × H)) (χ : G →* H)
    (hp : ∀ z ∈ ps, χ z.1 = z.2) (hb : ∀ g, χ g ^ s.factorial = 1)

include hp in
theorem bestPair_maps (N r : ℕ) : χ (bestPair N ps r).1 = (bestPair N ps r).2 := by
  rcases selectMax_mem (fun z : G × H => height r N z.2) ps with he | he
  · rw [bestPair, he]
    exact map_one _
  · exact hp _ he

include hp in
theorem imagePair_maps : χ (imagePair s ps).1 = (imagePair s ps).2 := by
  unfold imagePair
  induction smallPrimes s with
  | nil => exact map_one _
  | cons r rs ih =>
    rw [List.map_cons, List.prod_cons, Prod.fst_mul, Prod.snd_mul, map_mul, ih]
    simp only [part, map_pow, bestPair_maps ps χ hp]

theorem primarySize_coprime (N r : ℕ) (hr : r.Prime) (rs : List ℕ)
    (h : ∀ q ∈ rs, Nat.Prime q) (hn : r ∉ rs) :
    (primarySize N ps r).Coprime ((rs.map (primarySize N ps)).prod) := by
  induction rs with
  | nil => exact Nat.coprime_one_right _
  | cons q rs ih =>
    rw [List.map_cons, List.prod_cons]
    obtain ⟨hne, hn⟩ := not_or.mp (mt List.mem_cons.mpr hn)
    exact Nat.Coprime.mul_right ((((Nat.coprime_primes hr (h q List.mem_cons_self)).mpr
      hne).pow_left _).pow_right _) (ih (fun _ hq => h _ (List.mem_cons_of_mem _ hq)) hn)

variable [Finite H]
include hp hb

theorem part_order (r : ℕ) (hr : r.Prime) :
    orderOf (part s.factorial ps r).2 = primarySize s.factorial ps r := by
  have hn := Nat.factorial_ne_zero s
  have hx : (bestPair s.factorial ps r).2 ^ s.factorial = 1 := by
    rw [← bestPair_maps ps χ hp, hb]
  exact (projected_order hr hn _ hx).trans (congrArg (r ^ ·) (height_eq hr hn _ hx).symm)

theorem imagePair_order : orderOf (imagePair s ps).2 = imageOrder s ps := by
  suffices ∀ rs : List ℕ, rs.Nodup → (∀ q ∈ rs, Nat.Prime q) →
      orderOf (rs.map (part s.factorial ps)).prod.2 = (rs.map (primarySize s.factorial ps)).prod
    from this _ (smallPrimes_nodup s) (fun _ h => (mem_smallPrimes.mp h).1)
  intro rs hd h
  induction rs with
  | nil => exact orderOf_one
  | cons r rs ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
    have hr := h _ List.mem_cons_self
    have hh := fun q hq => h q (List.mem_cons_of_mem r hq)
    have ho := ih hd hh
    have ht := part_order s ps χ hp hb r hr
    rw [List.map_cons, List.prod_cons, Prod.snd_mul, List.map_cons, List.prod_cons, ← ht, ← ho]
    apply (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime
    rw [ht, ho]
    exact primarySize_coprime ps _ _ hr rs hh hn

theorem imageOrder_dvd : imageOrder s ps ∣ s.factorial := by
  rw [← imagePair_order s ps χ hp hb, orderOf_dvd_iff_pow_eq_one,
    ← imagePair_maps s ps χ hp, hb]

theorem input_order_dvd (z : G × H) (hz : z ∈ ps) : orderOf z.2 ∣ imageOrder s ps := by
  have hN := Nat.factorial_ne_zero s
  have ht := (Nat.pos_of_dvd_of_pos (imageOrder_dvd s ps χ hp hb) (Nat.factorial_pos _)).ne'
  have hx : z.2 ^ s.factorial = 1 := by rw [← hp z hz, hb]
  rw [← Nat.factorization_le_iff_dvd (orderOf_pos z.2).ne' ht]
  intro r
  by_cases hr : r.Prime
  · by_cases hd : r ∣ orderOf z.2
    · have hm := mem_smallPrimes.mpr ⟨hr,
        hr.dvd_factorial.mp (hd.trans (orderOf_dvd_iff_pow_eq_one.mpr hx))⟩
      rw [← hr.pow_dvd_iff_le_factorization ht, ← height_eq hr hN _ hx]
      have he : height r s.factorial z.2 ≤ height r s.factorial (bestPair s.factorial ps r).2 :=
        selectMax_le (fun z => height r s.factorial z.2) ps z hz
      exact (Nat.pow_dvd_pow r he).trans (List.dvd_prod
        (List.mem_map_of_mem (f := primarySize s.factorial ps) hm))
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hr]
    exact Nat.zero_le _

theorem imageOrder_annihilates (hg : listGroup (ps.map Prod.fst) = ⊤) (g : G) :
    χ g ^ imageOrder s ps = 1 := by
  let f := (powMonoidHom (imageOrder s ps)).comp χ
  have hle : listGroup (ps.map Prod.fst) ≤ f.ker := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    change χ z.1 ^ imageOrder s ps = 1
    rw [hp z hz, ← orderOf_dvd_iff_pow_eq_one]
    exact input_order_dvd s ps χ hp hb z hz
  rw [hg] at hle
  exact hle (Subgroup.mem_top g)

end GI.FiniteAlgebra.Transport
