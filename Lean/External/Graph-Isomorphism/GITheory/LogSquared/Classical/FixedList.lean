module

public import GITheory.LogSquared.Classical.Tuples
public import GITheory.LogSquared.Classical.OutputLines
public import GITheory.LogSquared.Classical.Seeds
public import GITheory.LogSquared.Classical.Covectors

@[expose] public section

/-!
# Computing one representative of every selected rational line
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Module Natural Submodule

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

variable {G I J : Type*} [Group G] [Group J] [MulAction G I] [DecidableEq I]
    [DecidableEq E] (ρ : G →* (V ≃ₗ[E] V)) (Q : ProjectiveRight E J (Dual E V))
    {s : List V}

def fixedList (t : List G) (u : List I) (hs : Spans E s)
    (fs : List (Dual E V)) (gens : List J) (limit : ℕ) :=
  let _ := formEq hs
  output Q (s.map (Dual.eval E V)) gens limit (seeds ρ t u s fs)

variable [FiniteDimensional E V] [Fintype I] [Finite J]

theorem fixedList_spec (μ : G →* J) (hl : Lifts Q μ (contra ρ))
    (h : fixedSpan ρ I = ⊤) {t : List G} (ht : ∀ g, g ∈ t)
    {u : List I} (hu : ∀ i, i ∈ u) (hs : Spans E s)
    {fs : List (Dual E V)} (hf : Spans E fs) {gens : List J} (hg : listGroup gens = ⊤)
    {limit : ℕ} (hb : μ.range.index * Fintype.card I ≤ limit) :
    FullList Q (finrank E V * limit) (fixedList ρ Q t u hs fs gens limit) := by
  let _ := formEq hs
  obtain ⟨hlen,hsp,hc⟩ := seeds_spec ρ ht hu hs hf h
  have he := hs.image (Dual.eval E V) (bijective_dual_eval E V).2
  exact FullList.weaken Q (output_spec Q he hg hsp (b := limit) (fun x hx =>
    ⟨(hc x hx).1,(outer_cover Q μ _ hl (hc x hx).2).mono hb⟩))
    (Nat.mul_le_mul_right limit hlen)

end GI.LogSquared.Classical.Twist.Data
