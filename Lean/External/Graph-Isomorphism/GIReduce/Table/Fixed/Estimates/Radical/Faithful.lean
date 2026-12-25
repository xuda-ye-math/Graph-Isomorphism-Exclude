module

public import GIReduce.Table.Fixed.Estimates.Radical.MarkedPrice
public import GITheory.Table.Label.JoinKernel

@[expose] public section

/-!
# Faithfulness of the actual mixed label action on the quotient

The statement applies to all labels before taking their active subset.
It holds for arbitrary quotient row actions, including a constant one.
Neither an automorphism order bound nor outer solvability is needed.
-/

namespace GI.Tables.Fixed.Radical

open GI.Simple GI.ChiefStep GI.Tables.Label GI.Tables.Label.Decode

variable {d k n a r v b : ℕ} {x : ImageTask d k} {B U : Node x}
    (hd : 5 ≤ d) (τ : RightAction x.P (Fin n)) (hb : B.group ≤ τ.toPerm.ker) (i : Fin n)

theorem numbered_kernel {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (f : sectionGroup B.group U.group ≃* (Fin r → T)) (e : T ≃ Fin b)
    (he : EmbedsSym d T) (hs : b ≤ (Scales.mk d).P ^ sparseExponent a 0) :
    (Correcting.numbered (B := B) (U := U) τ i f e he hs).points.toPerm.ker =
      centralizer B.group U.group := by
  let := e.decidableEq
  let δ := conjugation (B := B) (U := U) f
  exact (Factors.kernel δ (Joint.Sparse.marker e) (Joint.Sparse.nontrivial e) e).trans
    (kernel (B := B) (U := U) f)

theorem natural_kernel [IsSimpleGroup (Alt v)] [Group.IsPerfect (Alt v)]
    (f : sectionGroup B.group U.group ≃* (Fin r → Alt v)) (hv : 7 ≤ v) (hvd : v ≤ d) :
    (Correcting.natural (U := U) (a := a) τ hb i f hv hvd).points.toPerm.ker =
      centralizer B.group U.group := by
  let δ := conjugation (B := B) (U := U) f
  let A : Marking x.P := ⟨r*v,r,Letters.points hv δ,Letters.parents hv δ,Letters.layer hv δ,
    Marks.marked (row (U := U) τ hb i f)⟩
  let E : Marking x.P := ⟨r*2,r,Letters.signed hv δ,Letters.parents hv δ,
    Letters.orientations hv δ,Finset.univ⟩
  refine (A.join_kernel E).trans ?_
  change (Letters.points hv δ).toPerm.ker ⊓ (Letters.signed hv δ).toPerm.ker = _
  rw [Letters.kernel,← kernel (B := B) (U := U) f]
  exact inf_eq_left.mpr fun g hg =>
    (Letters.even_iff hv δ g).mpr ⟨1,(MonoidHom.mem_ker.mp hg).trans (map_one _).symm⟩

theorem Column.correct_kernel (c : Column B a) :
    (c.correct τ hb i hd).points.toPerm.ker = c.center := by
  obtain ⟨U,h,z⟩ := c
  cases z with
  | numbered w hs =>
    exact numbered_kernel (B := B) (U := U) τ i w.coordinates w.number
      (h.context.embeds w.coordinates w.positive) hs
  | letters w =>
    let : IsSimpleGroup (Alt w.v) := alternatingGroup.isSimpleGroup w.enough
    let : Group.IsPerfect (Alt w.v) := GI.Alternating.perfect w.enough
    exact natural_kernel (U := U) (a := a) τ hb i w.coordinates w.large (w.degree hd)

theorem Combine.marks_kernel (l : List (Column B a)) (g : x.P) :
    g ∈ (marks hd τ hb i l).points.toPerm.ker ↔ ∀ c ∈ l, g ∈ c.center := by
  induction l with
  | nil =>
    exact iff_of_true ((Marking.singleton_kernel (Marking.singleton x.P).points).symm ▸
      Subgroup.mem_top _) (by simp)
  | cons c l ih =>
    let M := (c.correct τ hb i hd).toMarking
    change g ∈ (M.join (marks hd τ hb i l)).points.toPerm.ker ↔ _
    rw [Marking.join_kernel,Subgroup.mem_inf,ih,List.forall_mem_cons]
    exact and_congr_left' (by rw [show M.points.toPerm.ker = c.center from
      c.correct_kernel hd τ hb i])

namespace Done

variable (z : Done x a) (hd : 5 ≤ d) (τ : RightAction x.P (Fin n))
    (hb : z.base.group ≤ τ.toPerm.ker) (i : Fin n)

theorem kernel_eq : (z.marking hd τ hb i).points.toPerm.ker = z.base.group := by
  ext g
  exact (Combine.marks_kernel hd τ hb i z.columns g).trans
    ((z.exact g).symm.trans ⟨fun h => z.finished h,fun h => z.toState.above h⟩)

def quotientAction : x.P ⧸ z.base.group →* Equiv.Perm (Fin (z.marking hd τ hb i).n) :=
  QuotientGroup.lift z.base.group (z.marking hd τ hb i).points.toPerm (z.kernel_eq hd τ hb i).ge

theorem faithful : Function.Injective (z.quotientAction hd τ hb i) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro y hy
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective z.base.group y
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr
    ((z.kernel_eq hd τ hb i).le (show g ∈ (z.marking hd τ hb i).points.toPerm.ker from hy)))

end Done

end GI.Tables.Fixed.Radical
