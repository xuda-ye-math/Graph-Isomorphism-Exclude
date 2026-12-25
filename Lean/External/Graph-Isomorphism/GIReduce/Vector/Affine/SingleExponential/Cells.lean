module

public import GIReduce.Vector.Affine.SingleExponential.Service
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.DirectTable

@[expose] public section

/-!
# Returning one chart to every row of the original affine cover

The two endpoints of a cell use the representatives of their rows.
Pulling back the complete image coset first restores the pointwise
kernel. Conjugating its ordered generators and shifting the representative
then gives a cell on the whole cover, even for a nonfaithful chart.
-/

noncomputable section

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch
open GI.Faithful GI.Tables GI.Vector.Homogeneous.Terminal

variable {p d a n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Frame.{0,0} p P d} {x : Job M} {w : x.Seed} {i : w.Index}

namespace Service

variable (L : Service a w i) (j k : w.Row)

def lifted := L.chart.pull (L.atPair j k)

def localMap (w : x.Seed) (i u : w.Index) : w.labels.stabilizer i →* M.G :=
  (MulAut.conj (w.send i u)⁻¹).toMonoidHom.comp (w.labels.stabilizer i).subtype

def rightShift (w : x.Seed) (i u v : w.Index) := (w.send i u)⁻¹ * w.send i v

def ambient :=
  Result.shift (localMap w i (w.index.symm j))
    (rightShift w i (w.index.symm j) (w.index.symm k)) (L.lifted j k)

private theorem move (u v : w.Index) (g : w.labels.stabilizer i) :
    localMap w i u g * rightShift w i u v = (w.send i u)⁻¹ * g.val * w.send i v := by
  change MulAut.conj (w.send i u)⁻¹ g.val * _ = _
  simp only [MulAut.conj_apply,inv_inv,rightShift,mul_assoc,mul_inv_cancel_left]

private theorem transported (u v : w.Index) :
    (fun g => localMap w i u g * rightShift w i u v) ''
        {g | (w.localAction i).act (w.source i u) g = w.target i v} =
      w.system.table x.target u v := by
  ext g
  constructor
  · rintro ⟨h,hh,rfl⟩
    simp only [move]
    let y := (w.send i u)⁻¹ * h.val * w.send i v
    have ha : w.labels.act u y = v := by
      have he := (w.labels.act_eq_iff _ _ _).mp (w.send_spec i u)
      simp only [y,w.labels.act_mul,he,(w.labels.mem_stabilizer _ _).mp h.property,w.send_spec]
    have hr : w.route i u y = h := by
      apply Subtype.ext
      change w.send i u * y * (w.send i (w.labels.act u y))⁻¹ = h.val
      rw [ha]
      simp [y,mul_assoc]
    have hi := w.test_iff i u y
    rw [ha,hr] at hi
    exact hi.mp hh
  intro hg
  have ha : w.labels.act u g = v := hg.1
  have hi := w.test_iff i u g
  rw [ha] at hi
  refine ⟨w.route i u g,hi.mpr hg,?_⟩
  simp only [move]
  simp [route,ha,mul_assoc]

theorem ambient_exact :
    answers (L.ambient j k) =
      w.system.table x.target (w.index.symm j) (w.index.symm k) := by
  rw [ambient,Result.shift_exact,lifted,Chart.pull_exact]
  exact transported _ _

def ordinaryCell : w.Cell (w.index.symm j) (w.index.symm k) :=
  let z := Result.leaf (extra := 0) (L.ambient j k) (L.ambient_exact j k)
  let q := z.shorten M.π M.points M.faithful M.full
  ⟨q.answer,q.correct,fun _ => z.short M.π M.points M.faithful M.full⟩

abbrev ordinaryEntry := (L.ordinaryCell j k).answer

theorem ordinary_exact :
    entries L.ordinaryEntry j k = w.system.table x.target (w.index.symm j) (w.index.symm k) :=
  (L.ordinaryCell j k).exact

def ordinaryTable : Tables.Input M.G where
  rows := w.points.length
  action := w.rowAction
  cell := L.ordinaryEntry
  compatible := by
    constructor
    · intro u v g hg
      rw [L.ordinary_exact] at hg
      exact (congrArg w.index hg.1).trans (w.index.apply_symm_apply v)
    · intro u u' v v' g h b hg hh hb
      rw [L.ordinary_exact] at hg hh hb ⊢
      exact w.table_compatible.ternary hg hh hb

variable (hs : M.action.Simple) (hn : ¬ Principal M.action x.f)

include hs in
theorem ordinary_solutions : L.ordinaryTable.solutions = x.solutions := by
  ext g
  rw [← w.table_exact hs]
  change (∀ j, g ∈ entries L.ordinaryEntry j (w.rowAction.act j g)) ↔ _
  simp only [L.ordinary_exact,w.rowAction_eq]
  exact (w.index.symm.surjective.forall
    (p := fun j => g ∈ w.system.table x.target j (w.labels.act j g))).symm

include hs in
theorem ordinary_good {b : Tables.Answer M.G}
    (hb : L.ordinaryTable.Good (Fintype.card P) b) : x.Good b := by
  refine ⟨hb.1.trans (L.ordinary_solutions hs),?_⟩
  rw [Nat.card_eq_fintype_card,← sq]
  exact hb.2

include hs hn in
theorem ordinary_size (hz : M.Bounds n) : M.SmallTable n L.ordinaryTable :=
  ⟨(w.row_bound hs hn).trans hz.dimension,fun j k => (L.ordinaryCell j k).short⟩

end Service
end GI.Vector.Affine.Job.Seed
