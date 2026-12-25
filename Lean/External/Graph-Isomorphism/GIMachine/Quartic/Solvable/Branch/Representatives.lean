module

public import GIMachine.Quartic.Solvable.Selection.Cosets
public import GIReduce.Algebra.Finite.Transport.Branches

@[expose] public section

/-!
# Ordered representatives for the solvable transport branches

The quotient test compares the inverses of two products. In the
numbered action this is one membership test for their right ratio.
The transversal uses precisely the parent frame's generator order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Branch

open Formula Image GI.Position.Batches GI.RAM.First.Affine.Chart

def reps (F : Frame) (s : List F.N.G) (cap : ℕ) :=
  transversals F.N.gens cap F.N.π F.N.points F.N.faithful F.N.full s

theorem bound (F : Frame) (s : List F.N.G) {cap : ℕ}
    (hi : (listGroup s).index ≤ cap) :
    (reps F s cap).length ≤ cap ∧ Covers (listGroup s) (reps F s cap) :=
  transversals_spec F.N.gens cap F.N.π F.N.points F.N.faithful F.N.full s F.N.generated hi

variable {α : Type} {Γ : Context α} {F : α → Frame} {s : ∀ a, List (F a).N.G}
    {cap : α → ℕ}

theorem representatives (h : Data Γ F) (hs : PermList Γ (fun a => (s a).map (F a).act))
    (hb : Num Γ cap) (hi : ∀ a, (listGroup (s a)).index ≤ cap a) :
    PermList Γ (fun a => (reps (F a) (s a) (cap a)).map (F a).act) := by
  let K := fun a => listGroup (s a)
  let f := fun a => (F a).act
  have hm : Seed.Matches Γ (fun a => cosets (K a)) (fun _ => QuotientGroup.mk 1) f := by
    intro β Δ e port hp x y hx hy
    have hn := h.degree.pull e port hp
    have test := PermList.member (Word.pull hs e port hp) (hx.mul (hy.inv hn) hn) hn
    apply test.congr
    intro z
    change bit ((F (e z)).act (x z) * ((F (e z)).act (y z))⁻¹ ∈
      listGroup ((s (e z)).map (F (e z)).act)) = _
    rw [← map_inv,← map_mul,listGroup_map,Subgroup.mem_map_iff_mem (F (e z)).faithful]
    exact congrArg bit (propext (cosets_iff _ _ _).symm)
  exact Selection.tails_word K f (fun a => (F a).N.gens)
    (fun a => Sift.fastMember (F a).N.π (F a).N.points (s a))
    (fun a => Sift.fastMember_correct (F a).N.π (F a).N.faithful (F a).N.points
      (F a).N.full (s a)) h.degree hb h.gens hi hm

end GI.RAM.First.Quartic.Inflation.Solvable.Branch
