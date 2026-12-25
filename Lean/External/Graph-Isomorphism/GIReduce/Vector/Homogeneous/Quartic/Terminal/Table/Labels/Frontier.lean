module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Grid
public import GIReduce.Table.Label.Frontier

@[expose] public section

/-!
# Complete fibers in cached subset matching

When the hidden subgroup fixes all rows it also fixes every subset.
After a valid prefix of the computation, each cached answer therefore
contains whole fibers, regardless of which target subset is read next.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Label

variable {G H L : Type} [Group G] [Group H] [Group L] {s d m : ℕ}
    {R : Numbered d s G} {D : Subgroup H} {μ : G →* L}

theorem Row.Rows.subset {ρ : RightAction H (Fin m)} {c : Cells H m}
    (hv : Row.Rows D c) (hf : D ≤ ρ.toPerm.ker) (X Y : Finset (Fin m)) :
    Stable D (Subset.Exact ρ (entries c) X Y) := by
  intro g h hg hh
  have ht := (ρ.ker_iff_fixed _).mp (hf hh)
  have hx : (Subset.action ρ).act X h = X := by
    ext x
    rw [Subset.mem_act]
    simp only [ht,exists_eq_right]
  constructor
  · rw [RightAction.act_mul,hx,hg.1]
  intro i hi
  rw [RightAction.act_mul,ht]
  exact hv _ _ (hg.2 _ hi) hh

theorem Safe.frontier (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (hi : μ.ker ≤ S.embed.range) {ρ : RightAction H (Fin m)} {c : Cells H m}
    (hf : μ.ker.comap S.embed ≤ ρ.toPerm.ker) (hc : Compatible ρ (entries c))
    (hv : Row.Rows (μ.ker.comap S.embed) c) : Safe μ (Frontier.solve S r t hd c) := by
  have h : ∀ l, l.Nodup → Safe μ (Frontier.loop S r t hd c l) := by
    intro l hl
    induction l with
    | nil => exact done _
    | cons x xs ih =>
      have ht := (List.nodup_cons.mp hl).2
      refine bind (ih ht) fun f hz => fill fun Y => ?_
      unfold Frontier.entry
      refine gather fun y => ?_
      unfold Frontier.trial
      split
      · refine impose S hd r t hi _ ?_
        simp only [List.forall_mem_cons]
        refine ⟨hv _ _,?_,fun _ ha => False.elim (List.not_mem_nil ha)⟩
        rw [show _ = _ from Frontier.loop_right S r t hd c ρ f hc xs ht hz (Y \ {y})]
        exact hv.subset hf _ _
      exact done _
  exact charge (bind (h _ (List.nodup_finRange _)) fun _ _ => done _)

end GI.Vector.Homogeneous.Terminal
