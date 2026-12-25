module

public import GIMachine.First.Affine.Single.Marks.Cycle
public import GIMachine.First.Affine.Single.Letters.Layer

@[expose] public section

/-!
# Reading the upper subgroup on the entire natural column

The forward permutation of an upper element acts separately in each
copy by its own coordinate. Equality of these permutations implies
equality in the chief section, hence equality on any rows fixed by the
lower subgroup. A single-coordinate three-cycle consequently has a
well-defined row permutation.
-/

noncomputable section

namespace GI.RAM.First.Affine.Single.Marks

open GI.Tables GI.Tables.Fixed GI.Tables.Label.Columns

variable (u : Chart.Job) {a : ℕ} (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (hs : ¬ u.Small a)

abbrev action : u.x.P →* Equiv.Perm (Fin (u.w.reps.length * u.size aut hs)) :=
  (u.largeColumn aut hs).space.action.toPerm

abbrev project := (Letters.coordinates u aut hs).toMonoidHom.comp u.step.context.project

theorem act_tag (g : u.step.context.U) (i : u.w.Index) (t : Fin (u.size aut hs)) :
    action u aut hs g.val (tag i t) = tag i ((project u aut hs g i).val t) := by
  have : IsSimpleGroup (Label.Decode.Alt (u.size aut hs)) :=
    alternatingGroup.isSimpleGroup (Letters.five u aut hs)
  have : Group.IsPerfect (Label.Decode.Alt (u.size aut hs)) :=
    GI.Alternating.perfect (Letters.five u aut hs)
  let δ := Letters.factorAction u aut hs
  have he : δ g.val = MulAut.conj (project u aut hs g) := by
    have : u.step.context.S.Normal := GI.ChiefStep.section_normal
    exact Simple.conjugation_inner (Letters.coordinates u aut hs) (u.step.context.project g)
  have hi : δ g.val⁻¹ = MulAut.conj (project u aut hs g)⁻¹ := by
    rw [map_inv, he, map_inv]
  change (Label.Letters.points (u.enough aut hs) δ).act (tag i t) g.val⁻¹ = _
  rw [Label.Letters.points_inner _ _ _ _ hi]
  simp

theorem determines (g h : u.step.context.U)
    (he : action u aut hs g.val = action u aut hs h.val) :
    u.step.context.project g = u.step.context.project h := by
  apply (Letters.coordinates u aut hs).injective
  funext i
  apply Subtype.ext
  apply Equiv.ext
  intro t
  apply tag_injective i
  exact (act_tag u aut hs g i t).symm.trans
    ((congrArg (fun σ => σ (tag i t)) he).trans (act_tag u aut hs h i t))

variable {n : ℕ} (τ : RightAction u.x.P (Fin n)) (hb : u.B.group ≤ τ.toPerm.ker)

include hb in
theorem agrees (g : u.x.P) (hg : g ∈ listGroup u.U.gens)
    (h : u.x.P) (hh : h ∈ listGroup u.U.gens)
    (he : action u aut hs g = action u aut hs h) : τ.toPerm g = τ.toPerm h := by
  rw [u.U.generated] at hg hh
  have eq := determines u aut hs ⟨g,hg⟩ ⟨h,hh⟩ he
  have same : QuotientGroup.mk' u.B.group g = QuotientGroup.mk' u.B.group h :=
    congrArg Subtype.val eq
  have mem : g / h ∈ u.B.group := QuotientGroup.eq_iff_div_mem.mp same
  exact div_eq_one.mp ((map_div τ.toPerm g h).symm.trans (MonoidHom.mem_ker.mp (hb mem)))

theorem lift (p : Fin n) (k : u.w.Index) (x y z : Fin (u.size aut hs)) :
    ∃ g ∈ listGroup u.U.gens, action u aut hs g = query k x y z ∧
      (Label.Factors.single k (cycle x y z) ∈ Radical.row (B := u.B) (U := u.U)
        τ hb p (Letters.coordinates u aut hs) ↔ τ.toPerm g p = p) := by
  let f := Letters.coordinates u aut hs
  let t := Label.Factors.single k (cycle x y z)
  obtain ⟨g,hg⟩ := u.step.context.onto (f.symm t)
  refine ⟨g.val, u.U.generated.symm ▸ g.property, ?_, ?_⟩
  · have e : project u aut hs g = t := (congrArg f hg).trans (f.apply_symm_apply t)
    apply Equiv.ext
    intro w
    obtain ⟨i,b,rfl⟩ := exists_tag w
    rw [act_tag, e, query_tag]
  · change (Radical.bar (B := u.B) τ hb).act p (f.symm t).val = p ↔ _
    rw [← hg]
    change (Radical.bar (B := u.B) τ hb).act p (QuotientGroup.mk' u.B.group g.val) = p ↔ _
    rw [Radical.bar_act]
    exact τ.act_eq_iff _ _ _

end GI.RAM.First.Affine.Single.Marks
