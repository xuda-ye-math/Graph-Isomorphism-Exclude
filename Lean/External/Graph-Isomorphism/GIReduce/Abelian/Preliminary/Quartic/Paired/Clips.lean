module

public import GIReduce.Abelian.Preliminary.Quartic.Paired.Chart

@[expose] public section

/-!
# Simultaneous clipping and the diagonal relation list

Each clip acts on both blocks by the same Boolean mask. This keeps
the two components aligned and realizes the whole paired row, even
when the center and the invisible subgroup are both nontrivial.
-/

namespace GI.Abelian.Preliminary.Paired

open GI.Faithful Centers Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    {Q : Subgroup (Perm t)} {I : Type} {K : I → Type} [∀ i, Group (K i)]
    (q : H →* G) (C : Cover.Chart H Q I n) (π : G →* Q)
    (e : π.ker ≃* (∀ i, K i)) (E : ∀ i, Subgroup (K i))
    [∀ i, (E i).Normal] [(product π e (Direct.centers E)).Normal]
    (h : C.Valid q π e)

local notation "Zs" => product π e (Direct.centers E)
local notation "Y" => pairs (MonoidHom.id G) Zs

variable (W : List H) (hw : listGroup W = (product π e (Direct.centers E)).comap q)

include h

theorem clip_mem (b : I → Bool) (x : carrier q Zs)
    (hx : top π Zs (denote q Zs x) = 1) :
    (C.clip b (fst q Zs x),C.clip b (snd q Zs x)) ∈ pairs q Zs := by
  let X : (top π Zs).ker := ⟨denote q Zs x,hx⟩
  have hr : π (q (snd q Zs x)) = 1 := (rightEntry π e E X).property
  obtain ⟨a,ha,ea⟩ := h.clip b (fst q Zs x) hx
  obtain ⟨c,hc,ec⟩ := h.clip b (snd q Zs x) hr
  have hon : (a.val,c.val) ∈ Y := by
    rw [row_iff]
    intro i
    rw [ea,ec]
    split
    · exact (decomposition π e E X i).property
    exact one_mem (row E i)
  rw [mem_pairs]
  change q (C.clip b (fst q Zs x)) * (q (C.clip b (snd q Zs x)))⁻¹ ∈ Zs
  rw [← ha,← hc]
  exact (mem_pairs _ _ _).mp hon

theorem read_clip (b : I → Bool) (x : carrier q Zs)
    (hx : top π Zs (denote q Zs x) = 1) :
    read q Zs (clip q Zs C W hw b x) = (C.clip b (fst q Zs x),C.clip b (snd q Zs x)) :=
  read_enter q Zs C W hw _ (clip_mem q C π e E h b x hx)

theorem clips :
    Clips (denote q Zs) (top π Zs) (decomposition π e E) (clip q Zs C W hw) := by
  intro b x hx
  let X : (top π Zs).ker := ⟨denote q Zs x,hx⟩
  have hr : π (q (snd q Zs x)) = 1 := (rightEntry π e E X).property
  obtain ⟨a,ha,ea⟩ := h.clip b (fst q Zs x) hx
  obtain ⟨c,hc,ec⟩ := h.clip b (snd q Zs x) hr
  have hm := clip_mem q C π e E h b x hx
  let A := denote q Zs (number q Zs ⟨_,hm⟩)
  have hu : A = denote q Zs (clip q Zs C W hw b x) :=
    congrArg (denote q Zs) (read_injective q Zs
      ((read_number q Zs _).trans (read_clip q C π e E h W hw b x hx).symm))
  have hv : A.val = (a.val,c.val) := by
    change (denote q Zs (number q Zs _)).val = _
    rw [denote_val,ha,hc]
    exact congrArg (q.prodMap q) (read_number q Zs _)
  have ht : top π Zs A = 1 := (congrArg π (congrArg Prod.fst hv)).trans a.property
  let T : (top π Zs).ker := ⟨A,ht⟩
  have h₁ : leftEntry π e E T = a := Subtype.ext (congrArg Prod.fst hv)
  have h₂ : rightEntry π e E T = c := Subtype.ext (congrArg Prod.snd hv)
  refine ⟨T,hu,fun i => Subtype.ext ?_⟩
  rw [decomposition_apply,h₁,h₂,ea,ec]
  split <;> rfl

theorem valid :
    (chart q Zs C W hw).Valid (denote q Zs) (top π Zs) (decomposition π e E) where
  top := chart_top q Zs C W hw π h.top
  onto := denote_onto q Zs h.onto
  denominator := invisible_ker q Zs C W hw h.denominator
  clip := clips q C π e E h W hw

variable [(product π e E).Normal] (N : List H) (hN : listGroup N = (product π e E).comap q)

include hN in
theorem cut :
    (chart q Zs C W hw).Cut (denote q Zs) (top π Zs) (decomposition π e E)
      (relations q Zs C W hw N) := by
  apply (valid q C π e E h W hw).product_cut (E := rowDiag E) (normal_rows π e E)
  rw [product_eq_diag]
  exact relations_comap q Zs C W hw _ N h.denominator hN

end GI.Abelian.Preliminary.Paired
