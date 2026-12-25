module

public import GIReduce.Bound.LogSquared.OneSided.Natural

@[expose] public section

/-!
# Projecting an eligible two-column computation back to its actor
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
open GI.Tables.Fixed.Joint
variable {T : Hint d R μ} (h : TerminalEntry.Gateway T F c w u N)
    {P : Type} [Group P] {E : Extension k H P} {τ : RightAction H (Fin n)} {i : Fin n}
    (D : Scope R H) (r : Rates) (hk : 1 ≤ k) (z : Labelling E τ i)
    (hg : GammaHat d z.extra.group) (hz : z.extra.degree ≤ Labels.allowance d N)
    (a : Cells H n) (fee : ℕ) (f : Inputs F c w u)

def tag : LocalBase d :=
  ⟨z.extra.degree,z.extra.group,hg,z.extra.gens,z.extra.generated⟩

def compare : Dialogue F c w u (Answer H) :=
  .charge fee ((relay (h.labels (tag z hg) hz) h.cap fee (z.inner D r hk a)).bind
    fun b => .done ((z.projection D).descend b))

theorem compare_exact (ht : ∀ j, ∃ g, τ.act i g = j) (hc : Compatible τ (entries a))
    (hp : SoundAt d (μ.prodMap (MonoidHom.id z.extra.group)) (z.inner D r hk a))
    (ok : Checks f (compare h D r hk z hg hz a fee)) :
    Exact ((compare h D r hk z hg hz a fee).run f) (Matches τ (entries a)) := by
  rw [Checks,compare,Query.requests,Query.requests_bind,Query.requests,List.append_nil] at ok
  have e : (relay (h.labels (tag z hg) hz) h.cap fee (z.inner D r hk a)).run f =
      (z.inner D r hk a).run (replies (h.labels (tag z hg) hz) h.cap fee f _ _ _) :=
    Query.run_substitute (fun q : (Joint.internal r).Request (addAuxiliary R z.extra) z.localInput =>
      send (h.labels (tag z hg) hz) h.cap (addAuxiliary R z.extra) fee q.val) f (z.inner D r hk a)
  rw [compare,Query.run,Query.run_bind,Query.run]
  erw [e]
  apply (z.projection D).descend_exact τ a
  exact (E.restriction z.labels).solve_exact (z.scope D) (Joint.internal r) z.localInput hk
    _ _ ((z.projection D).transitive τ i ht) ((z.projection D).compatible τ a hc)
    (checked (h.labels (tag z hg) hz) h.cap fee (z.inner D r hk a) f hp ok)

theorem compare_priced {W : ℕ} (hw : z.basis D r ≤ W) :
    let q := compare h D r hk z hg hz a fee
    q.localCost f ≤ fee + (W^43 + W^41*fee) ∧ (q.requests f).length ≤ W^41 := by
  let g := replies (h.labels (tag z hg) hz) h.cap fee f (addAuxiliary R z.extra) (Joint.internal r) z.localInput
  have he := (E.restriction z.labels).solve_within (z.scope D) (Joint.internal r)
    z.localInput hk _ g hw ((z.projection D).compact a)
  have ht := trace (h.labels (tag z hg) hz) h.cap fee (z.inner D r hk a) f
  simp only [compare,Query.localCost,Query.localCost_bind,Query.requests,Query.requests_bind,
    List.append_nil,add_zero,ht.2]
  exact ⟨Nat.add_le_add_left (Nat.add_le_add he.1 (Nat.mul_le_mul_right _ he.2.1)) _,
    ht.1.trans he.2.1⟩

end GI.LogSquared.Wide.OneSided
end
