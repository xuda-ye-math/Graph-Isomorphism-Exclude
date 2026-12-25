module

public import GIReduce.Table.Fixed.Merge.Price

@[expose] public section

/-!
# Moving one auxiliary group into a short question

A local program over G × Z can be required to use auxiliary degree
at most one. Every such extra group is trivial. Erasing it gives a
question with unchanged wreath length over the original G, using Z as
its single auxiliary group. Restoring the trivial coordinates converts
any valid answer back to a valid local answer.
-/

namespace GI.Tables.Fixed.Joint

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {s d : ℕ} (Z : LocalBase d) (q : Question d (G × Z.group))

def drop := Wreath.map (Fin q.problem.q) (MonoidHom.fst (G × Z.group) q.extra.group)
def insert := Wreath.map (Fin q.problem.q) (MonoidHom.inl (G × Z.group) q.extra.group)

theorem inverse (h : q.extra.degree ≤ 1) : Function.LeftInverse (insert Z q) (drop Z q) := by
  let : Subsingleton (Fin q.extra.degree) := Fin.subsingleton_iff_le_one.mpr h
  intro z
  refine Wreath.ext ?_ rfl
  exact funext fun i => Prod.ext rfl (Subsingleton.elim _ _)

def question : Question d G where
  extra := Z
  problem := ⟨q.problem.q, q.problem.positive, q.problem.short,
    q.problem.left.project (drop Z q), q.problem.right.project (drop Z q)⟩

def cap (s : ℕ) := (q.problem.q + q.problem.q * (s + Z.degree)) ^ 2

def restore (s : ℕ) (b : (question Z q).Reply) : q.Reply :=
  b.map fun x => GeneratorCoset.project (insert Z q)
    ⟨x.generators.take (cap Z q s),x.rep⟩

theorem restore_project (b : (question Z q).Reply)
    (hb : (question Z q).Good s b) :
    restore Z q s b = b.map (GeneratorCoset.project (insert Z q)) := by
  cases b with
  | none => rfl
  | some x =>
    have he : x.generators.length ≤ cap Z q s := hb.2 x rfl
    simp only [restore,Option.map_some]
    erw [List.take_of_length_le he]
    rfl

theorem restore_good (h : q.extra.degree ≤ 1) (b : (question Z q).Reply)
    (hb : (question Z q).Good s b) :
    q.Good (s + Z.degree) (restore Z q s b) := by
  rw [restore_project Z q b hb]
  constructor
  · have he : (GeneratorCoset.interpret b).solutions =
        (q.problem.left.project (drop Z q)).solutions ∩
        (q.problem.right.project (drop Z q)).solutions := hb.1
    rw [GeneratorCoset.project_correct, GeneratorCoset.project_correct,
      ← Set.image_inter (inverse Z q h).injective] at he
    exact (projected_solutions (insert Z q) b).trans
      ((congrArg (Set.image (insert Z q)) he).trans ((inverse Z q h).image_image _))
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hz
    rw [GeneratorCoset.project,List.length_map]
    apply le_trans (hb.2 x hx)
    exact Nat.pow_le_pow_left (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _) _

variable (R : Numbered d s G)

theorem size : (question Z q).measure R ≤ q.measure (addAuxiliary R Z) ^ 13 := by
  let N := q.measure (addAuxiliary R Z)
  have hn : 16 ≤ N := q.problem.min_measure _
  have ht : s + Z.degree + q.extra.degree + q.problem.q + 2 ≤ N := q.problem.header _
  have hg := q.problem.gens_le (addAuxiliary (addAuxiliary R Z) q.extra)
  rw [q.base_once] at hg
  have hl : q.problem.left.generators.length + q.problem.right.generators.length ≤ N :=
    q.problem.lists_le _
  have hw : N ≤ N ^ 3 := Nat.le_self_pow (by decide) _
  apply WreathRequest.size (addAuxiliary R Z) (question Z q).problem hn
    (by omega) (show q.problem.q + 1 ≤ N by omega) ((Nat.le_add_right _ _).trans hg)
  · simp only [question,GeneratorCoset.project,List.length_map]
    exact le_trans (Nat.le_add_right _ _) (hl.trans hw)
  · simp only [question,GeneratorCoset.project,List.length_map]
    exact le_trans (Nat.le_add_left _ _) (hl.trans hw)

end GI.Tables.Fixed.Joint
