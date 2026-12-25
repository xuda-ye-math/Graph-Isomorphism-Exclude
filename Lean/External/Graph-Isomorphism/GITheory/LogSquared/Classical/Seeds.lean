module

public import GITheory.LogSquared.Classical.FixedTests
public import GITheory.LogSquared.Classical.PickForms

@[expose] public section

/-!
# A deterministic spanning list of bounded-orbit covectors
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Module Natural Submodule

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

variable [DecidableEq E] {G I : Type*} [Group G] [MulAction G I] [DecidableEq I]
    (ρ : G →* (V ≃ₗ[E] V)) (t : List G) (u : List I) (s : List V) (fs : List (Dual E V))

def samples := u.flatMap fun i => solve fs (tests ρ t i s)

def seeds := selectForms s (samples ρ t u s fs)

theorem samples_length : (samples ρ t u s fs).length = u.length * fs.length := by
  induction u with
  | nil => simp [samples]
  | cons i u ih =>
    rw [samples,List.flatMap_cons,List.length_append,solve_length,List.length_cons,
      Nat.add_mul,one_mul,add_comm,← ih]
    rfl

variable {t u s fs} (ht : ∀ g, g ∈ t) (hu : ∀ i, i ∈ u) (hs : Spans E s) (hf : Spans E fs)

include ht hs hf in
theorem sample_mem {f : Dual E V} (h : f ∈ samples ρ t u s fs) :
    ∃ i : I, f ∈ fixed ρ (fun g j => g • j) i := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
  exact ⟨i,by rw [← fixed_solve ρ ht i hs hf]; exact subset_span hi⟩

include ht hu hs hf in
theorem samples_span (h : fixedSpan ρ I = ⊤) : Spans E (samples ρ t u s fs) := by
  rw [Spans,eq_top_iff,← h]
  apply span_le.mpr
  rintro f ⟨i,hi⟩
  rw [← fixed_solve ρ ht i hs hf] at hi
  exact span_mono (fun _ hx => List.mem_flatMap.mpr ⟨i,hu i,hx⟩) hi

variable [FiniteDimensional E V] [Fintype I]

include ht hu hs hf in
theorem seeds_spec (h : fixedSpan ρ I = ⊤) :
    (seeds ρ t u s fs).length ≤ finrank E V ∧ Spans E (seeds ρ t u s fs) ∧
      ∀ f ∈ seeds ρ t u s fs, f ≠ 0 ∧
        Covered (fun g => contra ρ g f) (Fintype.card I) := by
  refine ⟨(select_length s _).trans (finrank_le _),
    select_spans hs (samples_span ρ ht hu hs hf h),?_⟩
  intro f hmem
  obtain ⟨hm,hn⟩ := select_mem s _ f hmem
  obtain ⟨i,hi⟩ := sample_mem ρ ht hs hf hm
  refine ⟨hn,fixed_cover ρ _ hi ?_⟩
  intro g k j e
  change g • j = k • j at e
  rw [mul_smul,e,inv_smul_smul]

end GI.LogSquared.Classical.Twist.Data
