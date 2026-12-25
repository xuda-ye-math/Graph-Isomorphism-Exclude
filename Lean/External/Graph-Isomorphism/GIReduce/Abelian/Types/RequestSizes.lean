module

public import GIReduce.Abelian.Types.PrincipalRequest

@[expose] public section

/-!
# Sizes of normalized principal requests

Count the two generator lists on the actual execution trace before
assuming correctness of any cell. The denominator list used in the
return sift does not enter either input list.
-/

namespace GI.Abelian.Types.Projection.Recovery

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    {p : Projection H Q} (L : p.Recovery) (ρ : LinearRight F G V)

open GI.Abelian.Preliminary GI.FiniteAlgebra.Transport

variable [Finite V] [Fintype (Index ρ H)] [DecidableEq (Index ρ H)]
    (M : Index ρ H → Index ρ H → Option (GeneratorCoset G))
    (x y : V) (rows : List (Index ρ H)) (hr : ∀ a, a ∈ rows)
    (t : Option (GeneratorCoset Q)) (C : p.Chart ρ)
    (s : List G) (hs : listGroup s = ⊤) (k : List H) (hk : listGroup k = ⊤)
    {m : ℕ} (u : Q →* Equiv.Perm (Fin m)) (hu : Function.Injective u)
    (r : List (p.synchronized ρ))
    {X : Type*} [Fintype X] [DecidableEq X]
    (U : GI.Service.Domain G X) (A : ∀ a : Request C.map.range, a.Reply)

def rightLimit (cells top : ℕ) := top + rows.length * (cells + L.extra)

theorem issue_lengths (cells top : ℕ)
    (hm : ∀ i j z, M i j = some z → z.generators.length ≤ cells)
    (ht : ∀ z, t = some z → z.generators.length ≤ top)
    (v : Request C.map.range)
    (hv : v ∈ (L.issue ρ M rows hr t C s hs k hk u hu r U).requests A) :
    v.first.length ≤ L.rightLimit ρ rows cells top +
      (s.length + (m + C.width) * (C.width + m)) ∧
    v.second.generators.length ≤ L.rightLimit ρ rows cells top := by
  rw [issue,ChartAnswer.issue_requests] at hv
  obtain ⟨z,hz,hv⟩ := List.mem_flatMap.mp hv
  have hb := L.allowed_bound ρ M rows t C.map.rangeRestrict cells top hm ht z
    (Option.mem_toList.mp hz)
  obtain ⟨hl,hr'⟩ := ChartAnswer.first_length (p.outer ρ) C.map (chart_outer ρ C)
    (p.generators ρ rows s k) (p.generated ρ rows s k hr hs hk) u hu A
    (chartRequest (p.together ρ) C.map s z) v hv
  simp only [chartRequest,List.length_map] at hl hr'
  exact ⟨hl.trans (Nat.add_le_add_right hb _),hr'.le.trans hb⟩

end GI.Abelian.Types.Projection.Recovery
