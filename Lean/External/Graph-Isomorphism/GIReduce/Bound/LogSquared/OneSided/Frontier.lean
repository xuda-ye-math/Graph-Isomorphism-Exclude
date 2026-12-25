module

public import GIReduce.Bound.LogSquared.OneSided.Pair
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Labels.Transitions

@[expose] public section

/-!
# Valid prefixes for the subset cache and fragment constraints
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OneSided
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables GI.Tables.Fixed
open GI.Vector.Homogeneous.Terminal
variable {d w u N k s n m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G L H : Type} [Group G] [Group L] [Group H] {R : Numbered k s G}
    {μ : G →* L}
open GI.Tables.Label
variable {r : Rates} {t : Tables.Input G}
theorem frontier (bound : 1 ≤ d) (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ k)
    (hi : μ.ker ≤ S.embed.range) {ρ : RightAction H (Fin m)} {c : Cells H m}
    (hf : μ.ker.comap S.embed ≤ ρ.toPerm.ker) (hc : Compatible ρ (entries c))
    (hv : Row.Rows (μ.ker.comap S.embed) c) : SoundAt d μ (Frontier.solve S r t hd c) := by
  have h : ∀ l, l.Nodup → SoundAt d μ (Frontier.loop S r t hd c l) := by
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
      · refine impose bound S hd r t hi _ ?_
        simp only [List.forall_mem_cons]
        refine ⟨hv _ _,?_,fun _ ha => False.elim (List.not_mem_nil ha)⟩
        rw [show _ = _ from Frontier.loop_right S r t hd c ρ f hc xs ht hz (Y \ {y})]
        exact hv.subset hf _ _
      exact done _
  exact charge (bind (h _ (List.nodup_finRange _)) fun _ _ => done _)


variable {I J : Type} {P : Subgroup H}
    {A : Side H I} {B : Side H J} {T : I → J → Set H}

omit [Group H] in
theorem tabulate [DecidableEq I] [DecidableEq J] {cell : I → J → Cmd R r t (Answer H)}
    (h : ∀ i ∈ A.rows, ∀ j ∈ B.rows, SoundAt d μ (cell i j)) :
    SoundAt d μ (Label.tabulate A B cell) := by
  intro f hf w hw
  rw [Label.tabulate,Query.requests_bind,Query.requests,List.append_nil,Collect.requests] at hf hw
  obtain ⟨⟨i,j⟩,hij,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨hi,hj⟩ := List.mem_product.mp hij
  exact h i hi j hj f (fun z hz =>
    hf z (List.mem_flatMap.mpr ⟨(i,j),hij,hz⟩)) w hw

theorem cell (bound : 1 ≤ d) (S : Scope R H) (hd : 1 ≤ k) (hi : μ.ker ≤ S.embed.range) (p : Label.Name P)
    (hp : μ.ker.comap S.embed ≤ P) {c : Label.Grid H I J} (ha : Agrees A B c T)
    (hv : Complete (μ.ker.comap S.embed) T) (x : I × H) (y : J × H)
    (hx : x.1 ∈ A.rows) (hy : y.1 ∈ B.rows) :
    SoundAt d μ (p.cell S r t hd A B c x y) := by
  refine impose bound S hd r t hi _ ?_
  simp only [List.forall_mem_cons]
  refine ⟨?_,?_,fun _ hz => False.elim (List.not_mem_nil hz)⟩
  · change Stable _ (values c _ _)
    rw [ha _ hx _ hy]
    exact hv _ _
  rw [show _ = _ from p.move_exact S _ _]
  exact stable_same hp _ _

end GI.LogSquared.Wide.OneSided
end
