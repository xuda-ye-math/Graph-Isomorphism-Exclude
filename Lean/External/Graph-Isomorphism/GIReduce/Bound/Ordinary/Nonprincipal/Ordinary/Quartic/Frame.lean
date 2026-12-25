module

public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Job
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Slots
public import GIReduce.Bound.Ordinary.Exact.Solver

@[expose] public section

/-!
# A direct chart as an exact ordinary frame

Retain the same numbered action and the same top domain. The relation
subgroup may be larger than the original invisible subgroup. The roots
are compressed independently of the stage and the two input cosets.
-/

namespace GI.Abelian.Preliminary.Cover.Chart.Cut

open GI.Service GI.Faithful Subgroup

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} {N : List H} (h : C.Cut q π e N)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G) (z : Test H)

open GI.Faithful.Ordinary

variable [Fintype I] [DecidableEq I] (L : C.Layout)

structure Geometry : Prop where
  action : C.view.ρ.toPerm = H.subtype
  degree : t ≤ n
  linked : L.Linked h.toValid
  rows : ∀ i, Nontrivial (K i)

variable (data : h.Geometry L)

omit [Fintype I] [DecidableEq I] in
theorem top_ker : (Q.subtype.comp C.top).ker = C.top.ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,← map_one Q.subtype,
      Q.subtype_injective.eq_iff,MonoidHom.mem_ker]

def frame : Frame (h.job B hb hg z) where
  kernel := C.top.ker
  normal := C.top.normal_ker
  full := h.in_top
  generators := C.view.reduce C.roots
  generated := (C.view.reduce_eq _).trans C.generated
  short := (show (C.view.reduce C.roots).length ≤ n^2 by
      simpa only [Fintype.card_fin] using C.view.reduce_bound C.roots).trans
    (Nat.pow_le_pow_left (h.job B hb hg z).degree_le_measure 2)
  degree := t
  degree_le := data.degree
  top := Q.subtype.comp C.top
  via := top_ker.le
  m := C.slotCount
  count := (C.slotCount_eq.le).trans (Nat.succ_le_succ (Layout.Linked.count L h.toValid data.linked data.rows))
  owner := C.slotIndex ∘ L.owner
  slots := L.number
  equivariant g y := by
    have hh := L.number_moves g y
    rw [data.action] at hh
    exact hh
  trivial := L.number_trivial
  factor a := h.factor (h.cover B hb).project (h.cover B hb).ker_project (C.slotIndex.symm a)
  lift a := h.lift (C.slotIndex.symm a)
  value _ _ := h.factor_lift _ _ _ _
  same _ _ := h.same _ _ _ _
  different _ _ hne := h.different _ _ _ _ (C.slotIndex.symm.injective.ne hne)
  separate x := by
    refine Iff.trans ?_ (h.separate (h.cover B hb).project (h.cover B hb).ker_project x)
    refine ⟨fun hv i => ?_,fun hv a => hv (C.slotIndex.symm a)⟩
    obtain ⟨a,rfl⟩ := C.slotIndex.symm.surjective i
    exact hv a
  conjugate g x y hy a :=
    (congrArg (fun i => h.factor (h.cover B hb).project (h.cover B hb).ker_project i y)
      (L.number_symm g a)).trans (h.conjugate L data.linked _ _ g x y hy _)
  pointwise a x hx := by
    apply h.pointwise L data.linked (h.cover B hb).project (h.cover B hb).ker_project
    intro y hy
    rw [data.action]
    exact hx y (congrArg C.slotIndex hy |>.trans (C.slotIndex.apply_symm_apply a))

theorem frame_exact : (h.frame B hb hg z L data).Exact :=
  top_ker

theorem frame_order : (h.frame B hb hg z L data).topLog ≤ Nat.clog 2 (Nat.card Q) :=
  Nat.clog_mono_right _ ((Nat.card_congr (QuotientGroup.quotientKerEquivRange C.top).toEquiv).le.trans
    (Subgroup.card_le_card_group _))

end GI.Abelian.Preliminary.Cover.Chart.Cut
