module

public import GIReduce.LogSquared.Coordinates.NativeScan
public import GIReduce.LogSquared.Coordinates.Leaf
public import GIReduce.Algebra.Finite.Transport.Branches

@[expose] public section

/-!
# Translating the target in the genuine action before combining cosets
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section

namespace Genuine
variable {G : Type} [Group G] (ρ : LinearRight E G V) (K : Subgroup G)
    (v w : V) {b : ℕ}

def solutions : Set G := {g | ρ.act g v = w}

theorem closed : TernaryClosed (solutions ρ v w) := by
  intro g h k hg hh hk
  change ρ.act g v = w at hg
  change ρ.act h v = w at hh
  change ρ.act (g*h⁻¹*k) v = w
  rw [ρ.act_mul,ρ.act_mul,hg,← hh,← ρ.act_mul h h⁻¹,mul_inv_cancel,ρ.act_one,hh]
  exact hk

def restricted (u : V) : Set K := {g | ρ.act g.val v = u}

theorem translate (g : G) :
    restricted ρ K v (ρ.act g⁻¹ w) = {x : K | x.val*g ∈ solutions ρ v w} := by
  ext x
  change ρ.act x.val v = ρ.act g⁻¹ w ↔ ρ.act (x.val*g) v = w
  constructor
  · intro he
    rw [ρ.act_mul,he,← ρ.act_mul,inv_mul_cancel,ρ.act_one]
  intro he
  rw [← he,← ρ.act_mul,mul_inv_cancel_right]

def gather (rs : List G) (hc : GI.Position.Batches.Covers K rs)
    (localSolve : ∀ u, Dispatch.Result (restricted ρ K v u) 0 b) :
    Dispatch.Result (solutions ρ v w) 0 (rs.length*b) :=
  Dispatch.Result.gather K (fun g => (localSolve (ρ.act g⁻¹ w)).replace (translate ρ K v w g))
    rs hc (closed ρ v w)

variable {H : Type} [Group H] (e : H ≃* G)

def reindex (r : Dispatch.Result (solutions ρ v w) 0 b) :
    Dispatch.Result {h : H | ρ.act (e h) v = w} 0 b where
  answer := Dispatch.Result.shift e.symm.toMonoidHom 1 r.answer
  correct := by
    rw [Dispatch.Result.shift_exact,r.correct]
    ext h
    simp only [solutions,mul_one,Set.mem_image,Set.mem_ofPred_eq]
    change (∃ g, ρ.act g v = w ∧ e.symm g = h) ↔ ρ.act (e h) v = w
    constructor
    · rintro ⟨g,hg,rfl⟩
      rwa [e.apply_symm_apply]
    intro hh
    exact ⟨e h,hh,e.symm_apply_apply _⟩
  work := r.work
  bound := r.bound

end Genuine
end

end GI.LogSquared.Coordinates

