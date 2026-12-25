module

public import GIReduce.Bound.LogSquared.Wide.Child

@[expose] public section

/-!
# The restricted faithful child of a wide request

The paired lifts have their first and second coordinates in the
original operands. Hence the synchronized diagonal stays inside the
product of two copies of the actual local row group.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G H : Type} [Group G] [Group H] {d D s q : ℕ}

variable (r : Short D) (h : Admissible r d)
    (z : GeneratorCoset r.Top) (hz : r.topQuestion.Good (some z))

def localPair : GeneratorCoset (r.Local × r.Local) :=
  (r.paired r.computed z).project (r.second.prodMap r.second)

include h hz in
theorem second_class : GammaHat d (joint (localPair r z) (sync (localPair r z))) := by
  obtain ⟨W,hw,hs⟩ := h.rows
  apply sync_class _ _ (Star.outer_class W h.base hw)
  have he : (r.paired r.computed z).solutions = pairedSet r.first r.left.solutions
      r.right.solutions := Paired.liftPair_exact r.first r.left r.right
        r.computed.left r.computed.right hz.1
  rw [localPair,GeneratorCoset.project_correct,he]
  rintro _ ⟨p,hp,rfl⟩
  have hl := hs ((covered r.left r.right).1 hp.1)
  have hr := hs ((covered r.left r.right).2 hp.2.1)
  exact ⟨hl,hr⟩

def second := child (localPair r z) r.square (second_class r h z hz)

theorem second_degree :
    (second r h z hz).degree = 2 * r.q * (r.B.degree + 1) := r.squareDegree_eq

theorem second_size : (second r h z hz).measure ≤ r.measure^15 :=
  (child_size _ _ _).trans
    ((Nat.pow_le_pow_left r.square_le 5).trans_eq (pow_mul r.measure 3 5).symm)

def restore (a : (second r h z hz).Reply) : r.Reply :=
  r.restore r.computed z (promote (localPair r z) r.square (second_class r h z hz) a)

theorem restore_good (a : (second r h z hz).Reply) (ha : (second r h z hz).Good a) :
    r.Good (restore r h z hz a) :=
  r.restore_good z hz _
    (promote_good (localPair r z) r.square (second_class r h z hz) r.localGens
      r.localGens_spec a ha)

include hz in
theorem diagonal_length :
    (sync (localPair r z)).generators.length ≤ r.measure^7+1 := by
  rw [sync_length,localPair,GeneratorCoset.project,List.length_map]
  exact Nat.succ_le_succ (Short.paired_length hz)

end GI.LogSquared.Wide
