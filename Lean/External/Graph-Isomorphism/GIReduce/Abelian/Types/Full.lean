module

public import GIReduce.Abelian.Types.PrincipalRequest
public import GIReduce.Abelian.Preliminary.Cheap

@[expose] public section

/-!
# The principal right source is a full preimage

A numbered chart may contain invisible permutations. The right
transporter contains every lift of each of its denoted elements.
Normalization preserves this property, so small factors allow the
direct conversion without any further denominator computation.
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

variable (h : Exact ρ M x y) (ht : answers t = p.top ρ '' p.seek ρ x y)

include h ht hr in
theorem request_full (z : GeneratorCoset C.map.range)
    (hz : L.values ρ M rows t C = some z) :
    (chartRequest (p.together ρ) C.map s z).Full (chartDenote (p.denote ρ) C.map C.kernel) := by
  have he := L.values_eq ρ M x y rows t C h hr ht
  rw [hz] at he
  change chartDenote (p.denote ρ) C.map C.kernel '' z.solutions = _ at he
  have hv : z.solutions = p.second ρ C.map.rangeRestrict x y := by
    rw [← L.allowed_eq ρ M x y rows t C.map.rangeRestrict h hr ht]
    change _ = answers (L.values ρ M rows t C)
    rw [hz]
    rfl
  change _ ⁻¹' (_ '' z.solutions) = z.solutions
  rw [he,hv]
  ext u
  obtain ⟨w,rfl⟩ := C.map.rangeRestrict_surjective u
  rw [Set.mem_preimage,chartDenote_apply]
  constructor
  · exact fun hw => ⟨w,hw,rfl⟩
  · rintro ⟨v,hv,hvw⟩
    have he' := congrArg (chartDenote (p.denote ρ) C.map C.kernel) hvw
    rw [chartDenote_apply,chartDenote_apply] at he'
    rw [← he']
    exact hv

include h ht in
theorem issue_full (b : Request C.map.range)
    (hb : b ∈ (L.issue ρ M rows hr t C s hs k hk u hu r U).requests A) :
    b.Full (chartDenote (p.denote ρ) C.map C.kernel) := by
  rw [issue,ChartAnswer.issue_requests] at hb
  obtain ⟨z,hz,hb⟩ := List.mem_flatMap.mp hb
  rw [ChartAnswer.dialogue,Request.single_request,List.mem_singleton] at hb
  subst b
  exact Request.rebase_full _ _ _ _ (L.request_full ρ M x y rows hr t C s h ht z
    (Option.mem_toList.mp hz))

end GI.Abelian.Types.Projection.Recovery
