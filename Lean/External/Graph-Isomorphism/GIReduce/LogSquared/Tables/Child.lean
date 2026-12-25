module

public import GIReduce.LogSquared.Tables.Site

@[expose] public section

/-!
# Restricting a tagged family to its source stabilizer

The children may be copies carrying the old entries. In particular
the entries need not already force movement of the tags.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)
variable {E W : ℕ} (p : Layer ρ σ) (a : Fin m) (hf : μ.ker ≤ ρ.toPerm.ker)
    (c : Cells G n) (u : G) (f : Reply I)
variable (S : Site (p.children a).action B E W)

def childTable := (p.children a).restrict (alignTable ρ (entries c) (σ.stabilizer a) u)

theorem childCells_exact (hv : Row.Rows μ.ker c)
    (h : Valid f (childCells R hg rels hr p a c u)) (hf : μ.ker ≤ ρ.toPerm.ker) :
    entries ((childCells R hg rels hr p a c u).run f) = childTable p a c u := by
  unfold childCells
  exact matrix_exact _ f _ (fun i j =>
    slice_exact R hg rels hr ρ σ a c u f (inside p a hf) _ _ hv) h

theorem childTable_rectangle (hc : Rectangle (entries c)) :
    Rectangle (childTable p a c u) :=
  fun _ _ _ _ _ _ _ x y z => rectangle_align ρ (σ.stabilizer a) u hc x y z

theorem childTable_iff (g : σ.stabilizer a) :
    g ∈ Matches (p.children a).action (childTable p a c u) ↔
      g.val * u ∈ p.table (entries c) a (σ.act a u) := by
  rw [childTable,Roster.restrict_iff,p.table_iff,σ.act_mul,
    show σ.act a g.val = a from g.property]
  simp only [true_and,p.mem_children,alignTable,Set.mem_ofPred_eq,RightAction.comap_act,
    Subgroup.subtype_apply,ρ.act_mul]

theorem childTable_image :
    (fun g : σ.stabilizer a => g.val * u) ''
      Matches (p.children a).action (childTable p a c u) =
        p.table (entries c) a (σ.act a u) := by
  ext g
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (childTable_iff p a c u y).mp hy
  intro h
  have hm := ((p.table_iff _ _ _ _).mp h).1
  let y : σ.stabilizer a := ⟨g * u⁻¹, by
    rw [RightAction.mem_stabilizer,σ.act_mul,hm,σ.act_inv]⟩
  have hmul : y.val * u = g := inv_mul_cancel_right _ _
  exact ⟨y,(childTable_iff p a c u y).mpr (hmul.symm ▸ h),hmul⟩

theorem enter_exact (hc : Rectangle (entries c)) (hv : Row.Rows μ.ker c)
    (h : Valid f (enter R hg rels hr p a hf c u S)) :
    Exact ((enter R hg rels hr p a hf c u S).run f)
      (p.table (entries c) a (σ.act a u)) := by
  rw [enter,valid_bind,valid_bind] at h
  let y := (childCells R hg rels hr p a c u).run f
  have hy : entries y = childTable p a c u :=
    childCells_exact R hg rels hr p a c u f hv h.1 hf
  have ht : Row.Rows (μ.comp (σ.stabilizer a).subtype).ker y := by
    rw [Row.Rows,hy]
    intro i j g z hx hz
    change z.val * g.val * u ∈ entries c ((p.children a).atRow i)
      (ρ.act ((p.children a).atRow j) u)
    rw [mul_assoc]
    exact hv _ _ hx hz
  have he := factor_exact (Scope.stabilizer R σ a).base (hg.pull (σ.stabilizer a).subtype) _ (childRels_eq rels hr p a hf)
    _ S.part (Row.child_fixed p a hf) S.point S.transitive S.refinement y f
    (hy.symm ▸ childTable_rectangle p a c u hc) ht h.2.1
  rw [Exact,hy] at he
  rw [enter,Query.run_bind,Query.run_bind,Query.run,Exact,restore,shift_exact,Scope.send_exact,
    childSolve,he,Set.image_image]
  exact childTable_image p a c u

end GI.LogSquared.Star
