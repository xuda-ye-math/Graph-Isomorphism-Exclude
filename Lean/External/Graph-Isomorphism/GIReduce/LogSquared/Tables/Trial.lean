module

public import GIReduce.LogSquared.Tables.Branch

@[expose] public section

/-!
# One branch per reachable outer point

The orbit label alone determines the right coset. A failed
transporter search certifies that its branch is empty.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)

variable {E : ℕ} {a : Fin m}
variable (P : Plan μ ρ σ a B E) (c : Cells G n) (u : G) (f : Reply I)

def trial (j : Fin m) : Solver I (Answer G) :=
  match transporter R σ a j with
  | some w => branch R hg rels hr P c w.rep
  | none => .done none

variable (j : Fin m)

theorem trial_budget (hb : 1 ≤ B) :
    Budget B s (n^2 + E^3) f (trial R hg rels hr P c j) := by
  unfold trial
  split
  · exact branch_budget R hg rels hr P c _ f hb
  exact ⟨Nat.zero_le _,fun _ hj => False.elim (List.not_mem_nil hj)⟩

theorem trial_size : Compact s ((trial R hg rels hr P c j).run f) := by
  unfold trial
  split
  · exact branch_size R hg rels hr P c _ f
  exact fun _ he => by contradiction

theorem trial_exact (hc : Rectangle (entries c)) (hv : Row.Rows μ.ker c)
    (h : Valid f (trial R hg rels hr P c j)) :
    Exact ((trial R hg rels hr P c j).run f)
      (Matches ρ (entries c) ∩ {g | σ.act a g = j}) := by
  revert h
  unfold trial
  split
  · rename_i z hz
    intro h
    have he : RightSet (σ.stabilizer a) z.rep = {g | σ.act a g = j} := by
      ext g
      rw [mem_rightSet,RightAction.mem_stabilizer,σ.act_mul,σ.act_eq_iff,inv_inv,
        Layer.moves R a j hz]
      exact eq_comm
    rw [← he]
    exact branch_exact R hg rels hr P c _ f hc hv h
  rename_i hz
  intro _
  have he := transporter_exact R σ a j
  rw [hz] at he
  rw [← he]
  exact (Set.inter_empty _).symm

end GI.LogSquared.Star
