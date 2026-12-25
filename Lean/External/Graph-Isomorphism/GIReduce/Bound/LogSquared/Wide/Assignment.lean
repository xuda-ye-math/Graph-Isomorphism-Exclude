module

public import GIReduce.Bound.LogSquared.Wide.Room
public import GIReduce.LogSquared.Tables.Run

@[expose] public section

/-!
# A table assignment in the actual split frame

The quotient kernel suffices to recover the constrained diagonal.
The representative is handled by the right operand of the table.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G L : Type} [Group G] [Group L] {d D q k s : ℕ} {μ : G →* L}
open GI.Bound GI.Faithful.Ordinary
variable {j : Internal d} {F : Frame j} {c : Rules} {w N t : ℕ}
    {C : Base d (width d w) μ}
namespace Room
open GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
open GI.LogSquared.Star (tops covers left_inside right_inside)
variable (h : Room F c w C N t)
    {n m : ℕ} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) (p : Layer ρ σ) (a : Fin m)
    (x : Cells G n) (u : G) (l : List (σ.stabilizer a))
    (hl : Image.Covers (p.children a).action l)
    (hg : GammaHat d L) (hf : μ.ker ≤ ρ.toPerm.ker)
    (hq : (p.children a).points.length ≤ t)
    (rels : List G) (hr : listGroup rels = μ.ker)

variable (z : (p.grid a x u).Assignment) (hz : z ∈ Star.allowed (p.grid a x u) (tops p a l))

def issue : Packet F c w :=
  h.submit (Star.left z (tops p a l)) (p.right R a u) (p.positive a) hq
    (Row.child_class p a hg hf) (left_inside p a x u l hl z hz) (right_inside R p a u)

theorem issue_degree :
    (h.issue R p a x u l hl hg hf hq z hz).val.sourceDegree ≤ N^3 :=
  h.grade _ _ _ _ _ _ _

variable (y : (h.issue R p a x u l hl hg hf hq z hz).val.Reply)

def finish : Answer G :=
  Star.decode R p a (C.receive (Star.left z (tops p a l)) (p.right R a u)
    (p.positive a) (hq.trans h.limit) R rels y)

include hr in
theorem finish_exact (hc : Rectangle (entries x)) (hv : Row.Rows μ.ker x)
    (hy : (h.issue R p a x u l hl hg hf hq z hz).val.Good y) :
    Exact (h.finish R p a x u l hl hg hf hq rels z hz y)
      (p.table (entries x) a (σ.act a u)) :=
  Star.decode_exact R p a x u l hl z hz hc hf hv _
    (C.receive_exact _ _ (p.positive a) (hq.trans h.limit) R rels hr y hy.1)

end Room
end GI.LogSquared.Wide
