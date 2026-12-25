module

public import GIReduce.Table.Fixed.Estimates.Radical.Column

@[expose] public section

/-!
# Computing a relative centralizer by a kernel

The kernel of the conjugation action on a column is exactly the
centralizer modulo the lower node. Compute its intersection with the
current node on the disjoint union of the original and label domains,
then compress on the original domain.
-/

namespace GI.Tables.Fixed.Radical

open GI.ChiefStep GI.Tables.Label GI.Tables.Fixed.Joint

variable {d k a : ℕ} {x : ImageTask d k} {B U : Node x}

def conjugation {T : Type} [Group T] (e : sectionGroup B.group U.group ≃* T) :
    x.P →* MulAut T :=
  let _ := section_normal (B := B.group) (U := U.group)
  (Simple.conjugation e).comp (QuotientGroup.mk' B.group)

theorem kernel {T : Type} [Group T] (e : sectionGroup B.group U.group ≃* T) :
    (conjugation (B := B) (U := U) e).ker = centralizer B.group U.group := by
  have := section_normal (B := B.group) (U := U.group)
  change (Simple.conjugation e).ker.comap (QuotientGroup.mk' B.group) = _
  rw [Simple.conjugation_kernel]
  rfl

structure Space (B U : Node x) (n : ℕ) where
  action : RightAction x.P (Fin n)
  exact : action.toPerm.ker = centralizer B.group U.group

namespace Column

variable (c : Column B a)

def space : Space B c.upper c.degree := by
  unfold degree
  cases c.chart with
  | numbered z _ =>
    letI := z.number.decidableEq
    let δ := conjugation (B := B) (U := c.upper) z.coordinates
    exact ⟨Factors.points δ (Sparse.marker z.number) (Sparse.nontrivial z.number) z.number,
      (Factors.kernel _ _ _ _).trans (kernel (B := B) (U := c.upper) z.coordinates)⟩
  | letters z =>
    letI : IsSimpleGroup (Decode.Alt z.v) := alternatingGroup.isSimpleGroup z.enough
    letI : Group.IsPerfect (Decode.Alt z.v) := GI.Alternating.perfect z.enough
    let δ := conjugation (B := B) (U := c.upper) z.coordinates
    exact ⟨Letters.points z.large δ,
      (Letters.kernel _ _).trans (kernel (B := B) (U := c.upper) z.coordinates)⟩

abbrev center := centralizer B.group c.upper.group

theorem contains : B.group ≤ c.center :=
  (QuotientGroup.ker_mk' _).symm.le.trans ((QuotientGroup.mk' _).ker_le_comap _)

theorem misses : ¬ c.upper.group ≤ c.center := by
  intro h
  exact c.step.nonabelian (Subgroup.le_centralizer_iff_isMulCommutative.mp
    (Subgroup.map_le_iff_le_comap.mpr h))

variable (K : Node x)

def centralize : Node x where
  group := K.group ⊓ c.center
  normal := by
    rw [center,← c.space.exact]
    infer_instance
  gens := Fibers.compress x.base ((RightAction.ofPerm x.P.subtype).kernelList
    c.space.action (List.finRange x.b) (List.finRange c.degree) K.gens)
  generated := by
    rw [Fibers.compress_exact,RightAction.kernelList_correct _ _ _ _ _ List.mem_finRange
      (RightAction.sum_base_of_faithful _ _ _ _ List.mem_finRange (by
        rw [RightAction.toPerm_ofPerm]; exact x.P.subtype_injective) _),K.generated,c.space.exact]
  length := Fibers.compress_length _ _

theorem centralize_lt (h : c.upper.group ≤ K.group) : (c.centralize K).group < K.group :=
  lt_of_le_not_ge inf_le_left fun he => c.misses (h.trans (he.trans inf_le_right))

end Column

end GI.Tables.Fixed.Radical
