module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Labels.Point

@[expose] public section

/-!
# Grouping, fragments and rectangular grids

Grouping preserves full fibers because it preserves the witnesses at
both ends of every row. Refinement uses normality of the kernel to
handle conjugation by the label of a source fragment. Only indices in
the actual Cartesian product of row lists need a projected safety proof.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Label

variable {G H L I J : Type} [Group G] [Group H] [Group L] {s d : ℕ}
    {R : Numbered d s G} {D M P : Subgroup H} {μ : G →* L}
    {A : Side H I} {B : Side H J} {T : I → J → Set H}

theorem Complete.grouped (hv : Complete D T) (A : Side H I) (B : Side H J)
    (M : Subgroup H) [DecidablePred (· ∈ M)] : Complete D (Label.grouped A B T M) := by
  intro a b g h hg hh
  constructor
  · intro i hi
    obtain ⟨j,hj,he⟩ := hg.1 i hi
    exact ⟨j,hj,hv i j he hh⟩
  intro j hj
  obtain ⟨i,hi,he⟩ := hg.2 j hj
  exact ⟨i,hi,hv i j he hh⟩

theorem stable_same [D.Normal] (hp : D ≤ P) (x y : H) :
    Stable D {g | Same P (x * g) y} := by
  intro g h hg hh
  have hf : Same P (x * h) x := hp (Subgroup.Normal.conj_mem h hh x)
  change Same P (x * (h * g)) y
  rw [← mul_assoc]
  exact (hf.post g).trans hg

theorem Complete.refined [D.Normal] (hv : Complete D T) (A : Side H I) (B : Side H J)
    (hp : D ≤ P) : Complete D (Label.refined A B T P) := by
  intro x y g h hg hh
  exact ⟨hv _ _ hg.1 hh,stable_same hp _ _ hg.2 hh⟩

namespace Safe

variable {r : Rates} {t : Tables.Input G}

omit [Group H] in
theorem tabulate [DecidableEq I] [DecidableEq J] {cell : I → J → Cmd R r t (Answer H)}
    (h : ∀ i ∈ A.rows, ∀ j ∈ B.rows, Safe μ (cell i j)) :
    Safe μ (Label.tabulate A B cell) := by
  intro f hf w hw
  rw [Label.tabulate,Query.requests_bind,Query.requests,List.append_nil,Collect.requests] at hf hw
  obtain ⟨⟨i,j⟩,hij,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨hi,hj⟩ := List.mem_product.mp hij
  exact h i hi j hj f (fun z hz =>
    hf z (List.mem_flatMap.mpr ⟨(i,j),hij,hz⟩)) w hw

theorem cell (S : Scope R H) (hd : 1 ≤ d) (hi : μ.ker ≤ S.embed.range) (p : Label.Name P)
    (hp : μ.ker.comap S.embed ≤ P) {c : Label.Grid H I J} (ha : Agrees A B c T)
    (hv : Complete (μ.ker.comap S.embed) T) (x : I × H) (y : J × H)
    (hx : x.1 ∈ A.rows) (hy : y.1 ∈ B.rows) :
    Safe μ (p.cell S r t hd A B c x y) := by
  refine impose S hd r t hi _ ?_
  simp only [List.forall_mem_cons]
  refine ⟨?_,?_,fun _ hz => False.elim (List.not_mem_nil hz)⟩
  · change Stable _ (values c _ _)
    rw [ha _ hx _ hy]
    exact hv _ _
  rw [show _ = _ from p.move_exact S _ _]
  exact stable_same hp _ _

end Safe
end GI.Vector.Homogeneous.Terminal
