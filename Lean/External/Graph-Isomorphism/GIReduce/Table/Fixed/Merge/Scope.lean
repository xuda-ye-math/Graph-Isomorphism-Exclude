module

public import GIReduce.Table.Fixed.Service

@[expose] public section

/-!
# Asking a stabilizer question on the original base

Embed every local coordinate by the given inclusion of H into G. Keep
the outer permutation and any auxiliary group fixed. The inverse on
answers is applied to generators and representative after the solution
set has been shown to lie in the embedded image.
-/

namespace GI.Tables.Fixed.Scope

open GI.Faithful

variable {G H : Type} [Group G] [Group H] {s d : ℕ}
    {R : Numbered d s G} (S : Scope R H) (q : Question d H)

def sendWreath :=
  Wreath.map (Fin q.problem.q) (S.embed.prodMap (MonoidHom.id q.extra.group))

abbrev rebase : Question d G where
  extra := q.extra
  problem := ⟨q.problem.q, q.problem.positive, q.problem.short,
    q.problem.left.project (S.sendWreath q), q.problem.right.project (S.sendWreath q)⟩

def readWreath (z : (S.rebase q).problem.Source) : q.problem.Source :=
  ⟨fun i => (S.back (z.base i).1, (z.base i).2), z.outer⟩

theorem inverseWreath : Function.LeftInverse (S.readWreath q) (S.sendWreath q) := by
  intro z
  refine Wreath.ext ?_ rfl
  exact funext fun i => Prod.ext (S.inverse (z.base i).1) rfl

def readReply (b : (S.rebase q).Reply) : q.Reply :=
  b.map (GeneratorCoset.lift (S.readWreath q) [])

theorem preimage (b : (S.rebase q).Reply)
    (hb : (GeneratorCoset.interpret b).solutions ⊆ Set.range (S.sendWreath q)) :
    (GeneratorCoset.interpret (S.readReply q b)).solutions =
      (S.sendWreath q) ⁻¹' (GeneratorCoset.interpret b).solutions := by
  cases b with
  | none => rfl
  | some z =>
    apply GeneratorCoset.lift_correct _ _ _ z _ _ hb
    · rw [(S.sendWreath q).ker_eq_bot (S.inverseWreath q).injective]
      simp [listGroup]
    · rintro _ ⟨y,rfl⟩
      rw [S.inverseWreath q y]

theorem readReply_good (b : (S.rebase q).Reply) (hb : (S.rebase q).Good s b) :
    q.Good s (S.readReply q b) := by
  constructor
  · have he : (GeneratorCoset.interpret b).solutions =
        (q.problem.left.project (S.sendWreath q)).solutions ∩
        (q.problem.right.project (S.sendWreath q)).solutions := hb.1
    rw [GeneratorCoset.project_correct, GeneratorCoset.project_correct,
      ← Set.image_inter (S.inverseWreath q).injective] at he
    rw [S.preimage q b (he.le.trans (Set.image_subset_range _ _)), he,
      Set.preimage_image_eq _ (S.inverseWreath q).injective]
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hz
    rw [GeneratorCoset.length_lift, List.length_nil, Nat.add_zero]
    exact hb.2 _ hy

theorem rebase_size {N : ℕ} (hn : 16 ≤ N) (hs : s + q.extra.degree + 1 ≤ N)
    (hq : q.problem.q + 1 ≤ N) (hg : R.gens.length + q.extra.gens.length ≤ N)
    (hl : q.problem.left.generators.length ≤ N ^ 3)
    (hr : q.problem.right.generators.length ≤ N ^ 3) :
    (S.rebase q).measure R ≤ N ^ 13 := by
  apply WreathRequest.size (addAuxiliary R (S.rebase q).extra) (S.rebase q).problem hn hs hq
  · rw [(S.rebase q).base_once]
    exact hg
  · simpa only [rebase, GeneratorCoset.project, List.length_map] using hl
  · simpa only [rebase, GeneratorCoset.project, List.length_map] using hr

end GI.Tables.Fixed.Scope
