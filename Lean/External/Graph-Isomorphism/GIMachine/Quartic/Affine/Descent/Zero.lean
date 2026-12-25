module

public import GIMachine.Quartic.Affine.Descent.Words
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# The zero module

In dimension zero every cocycle value and the target coincide. The
solver returns the compression of the original generators, in their
original order, with identity representative. The faithful numbering
preserves every membership decision used by the compressor.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine Formula Labels

structure Root (i : ℕ) extends Problem i where
  initial : Inflated.AffineInput M i N

namespace Root

variable {i : ℕ} (D : ∀ d, Procedures d i) (z : Root i)

def positive := decide (0 < z.M.dimension)

def result := z.output D z.initial

def tagged := z.positive :: z.input

def trivial := true :: ((Codec.permutation z.m).list.put (compressGenerators (z.M.gens.map z.u)) ++
  (Codec.permutation z.m).put 1)

def child (hz : z.positive = true) : Positive i :=
  ⟨⟨z.d,z.hd,z.N,z.p,z.P,z.M,z.m,z.u,z.view,z.x,Frame.Envelope.initial z.initial⟩,
    of_decide_eq_true hz⟩

theorem positive_eq (hz : z.positive = true) :
    z.result D = (z.child hz).result D := by
  have hn : 0 < z.M.dimension := of_decide_eq_true hz
  change Solvable.reply z.u ((D z.d).solve z.x z.initial).1.answer = _
  rw [Procedures.solve,dite_eq_left hn]
  rfl

theorem compressed :
    Solvable.reply z.u (some ⟨compressWith (Sift.fastMember z.M.π z.M.points) z.M.gens,1⟩)
      = z.trivial := by
  have he := Window.compress_map z.u z.view.faithful
    (Sift.fastMember_correct z.M.π z.M.faithful z.M.points z.M.full) groupMember_spec z.M.gens
  change (true :: ((Codec.permutation z.m).list.put
    ((compressWith (Sift.fastMember z.M.π z.M.points) z.M.gens).map z.u) ++
      (Codec.permutation z.m).put (z.u 1))) = _
  rw [← he,map_one]
  rfl

theorem zero_eq (hz : z.positive = false) : z.result D = z.trivial := by
  have hn : ¬ 0 < z.M.dimension := of_decide_eq_false hz
  have sub : Subsingleton z.M.V :=
    not_nontrivial_iff_subsingleton.mp (mt z.M.dimension_pos_iff.mpr hn)
  change Solvable.reply z.u ((D z.d).solve z.x z.initial).1.answer = _
  rw [Procedures.solve,dite_eq_right hn]
  simp only
  unfold Job.constant
  split
  · exact z.compressed
  · rename_i h
    exact (h (sub.elim _ _)).elim

theorem test : Transform (fun z : Root i => z.input) tagged := by
  intro α Γ f h
  have hd := (Problem.read (fun a => (f a).toProblem) h).2.dimension
  apply ((Word.iteLt (Num.const Γ 0) hd (Word.bit Γ true) (Word.bit Γ false)).append h).congr
  intro a
  by_cases he : 0 < (f a).M.dimension <;> simp [tagged,positive,he]

theorem trivial_word : Transform (fun z : Root i => z.input) trivial := by
  intro α Γ f h
  have hd := (Problem.read (fun a => (f a).toProblem) h).2
  exact (Word.bit Γ true).append
    (Word.append (hd.perms.compressed hd.degree) (Scan.Table.identity hd.degree))

end Root

end GI.RAM.First.Quartic.Inflation.Affine.Descent
