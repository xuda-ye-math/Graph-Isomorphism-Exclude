module

public import GIReduce.LogSquared.Tables.FactorScale
public import GIReduce.LogSquared.Tables.Cover

@[expose] public section

/-!
# A transitive row subgroup for one tag

The three bounds concern width, leaves and outer cosets. A one-row
fiber uses the entire row image and a direct one-point refinement.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)
variable {E W : ℕ}

structure Site (ρ : RightAction G (Fin n)) (B E W : ℕ) where
  part : Node ρ.toPerm.range
  point : Fin n
  transitive : (onRows ρ part).Transitive
  refinement : Refinement (onRows ρ part) point B E
  outer : part.group.index ≤ W

def whole (ρ : RightAction G (Fin n)) : Node ρ.toPerm.range :=
  ⟨⊤,fun _ => isTrue trivial⟩

def singleton (ρ : RightAction G (Fin n)) (hn : n = 1) (hb : 1 ≤ B)
    (he : 1 ≤ E) (hw : 1 ≤ W) : Site ρ B E W where
  part := whole ρ
  point := ⟨0,Nat.zero_lt_one.trans_le hn.ge⟩
  transitive := by
    subst n
    exact fun i j => ⟨1,Subsingleton.elim _ _⟩
  refinement := direct (partList R ρ (whole ρ)) _ _ (hn.le.trans hb) (hn.le.trans he)
  outer := by rw [whole,Subgroup.index_top]; exact hw

variable {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (p : Layer ρ σ) (a : Fin m) (hf : μ.ker ≤ ρ.toPerm.ker)
    (c : Cells G n) (u : G) (f : Reply I)

variable (S : Site (p.children a).action B E W)

include p hf in
theorem inside : μ.ker ≤ σ.stabilizer a :=
  fun g hg => (σ.ker_iff_fixed g).mp (Row.parent_fixed p hf hg) a

def childRels := Service.liftList (σ.stabilizer a) rels (hr.le.trans (inside p a hf))

theorem childRels_eq : listGroup (childRels rels hr p a hf) = (μ.comp (σ.stabilizer a).subtype).ker := by
  rw [childRels,Service.liftList_eq,hr]
  rfl

def childSolve (y : Cells (σ.stabilizer a) (p.children a).points.length) :
    Solver I (Answer (σ.stabilizer a)) :=
  factor (Scope.stabilizer R σ a).base (hg.pull (σ.stabilizer a).subtype) _ (childRels_eq rels hr p a hf)
    (p.children a).action S.part (Row.child_fixed p a hf) S.point S.transitive S.refinement y

def childCells :=
  matrix fun i j : (p.children a).Index =>
    slice R hg rels hr ρ σ a c u ((p.children a).atRow i) ((p.children a).atRow j)

def enter : Solver I (Answer G) :=
  (childCells R hg rels hr p a c u).bind fun y =>
    (childSolve R hg rels hr p a hf S y).bind fun z => .done (restore R u z)

end GI.LogSquared.Star
