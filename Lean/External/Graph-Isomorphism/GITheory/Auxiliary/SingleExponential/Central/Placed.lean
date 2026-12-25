module

public import GITheory.Auxiliary.SingleExponential.Central.Assembly
public import GITheory.Auxiliary.SingleExponential.Central.Kronecker

@[expose] public section

/-!
# Placing the local lifts on the full tensor product

Each factor acts in its own coordinate. Placing its matrix in that
coordinate carries its scalar defect to the full scalar matrix. Pairs
from distinct coordinates commute already before taking classes.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Layer

variable {A : Type} [Group A] (L : Layer A)

open Matrix.GeneralLinearGroup Tensor

variable {F G E R : Type} [Field F] [DecidableEq F] [Group G] [Group E]
    [Fintype R] [DecidableEq R] (D : Extension F E G) (f : A →* G)

theorem enough : 9 ≤ Nat.card (Fin L.n) := (by decide : 9 ≤ 1024).trans L.letters

def factor (i : L.I) : Factor D (f.comp (L.embed i)) L.distinct :=
  Classical.choice (Factor.exists_of_large D _ L.distinct L.enough)

def place (R : Type) [Fintype R] [DecidableEq R] (i : L.I) :
    GL (Index (Fin L.n)) F →* GL (L.Basis × R) F :=
  (Tensor.left R).comp (Tensor.slot i)

omit [DecidableEq F] in
theorem place_scalar (i : L.I) (c : Fˣ) :
    L.place R i (scalar (Index (Fin L.n)) c) = scalar (L.Basis × R) c := by
  rw [place,MonoidHom.comp_apply,slot_scalar,left_scalar]

def item (R : Type) [Fintype R] [DecidableEq R] (i : L.I) (j : L.Points) :
    D.Class (L.Basis × R) :=
  D.pair ((L.factor D f i).x j) (L.place R i ((L.factor D f i).doubled j))

theorem item_label (i : L.I) (j : L.Points) :
    D.down _ (L.item D f R i j) = f (L.generator i j) :=
  (L.factor D f i).normal.image j

theorem item_action (i : L.I) :
    ∃ s : L.T →* D.Class (L.Basis × R), ∀ j, s (cycle L.distinct j) = L.item D f R i j := by
  let B := L.factor D f i
  obtain ⟨s,_,hs⟩ := B.realize (fun j => L.place R i (B.doubled j))
    (fun j => by rw [← map_pow,B.doubled_cube,map_one])
    (fun j k h => by rw [← map_mul,← map_pow,B.doubled_pair j k h,place_scalar])
  exact ⟨s,hs⟩

theorem item_commute {i j : L.I} (hij : i ≠ j) (r s : L.Points) :
    Commute (L.item D f R i r) (L.item D f R j s) := by
  let B := L.factor D f i
  let C := L.factor D f j
  have hx : Commute (B.x r) (C.x s) := by
    have he : ∀ y, MulAut.conj (D.p (B.x r)) (f (L.embed j y)) = f (L.embed j y) := by
      intro y
      rw [B.normal.image,MonoidHom.comp_apply,MulAut.conj_apply,
        ((L.commute hij _ _).map f).eq,mul_inv_cancel_right]
    exact mul_inv_eq_iff_eq_mul.mp (C.same C L.enough (B.x r) he s)
  have hm : Commute (L.place R i (B.doubled r)) (L.place R j (C.doubled s)) :=
    (Tensor.commute hij _ _).map (Tensor.left R)
  exact (show Commute (B.x r,L.place R i (B.doubled r)) (C.x s,L.place R j (C.doubled s))
    from Prod.ext hx.eq hm.eq).map (D.bundle _)

variable {Y : Type} [Group Y]

theorem commutes (s : L.T →* Y) (y : Y)
    (h : ∀ j, Commute y (s (cycle L.distinct j))) (x : L.T) : Commute y (s x) := by
  have e : (MulAut.conj y).toMonoidHom.comp s = s := by
    apply hom_ext L.distinct
    intro j
    exact mul_inv_eq_iff_eq_mul.mpr (h j).eq
  exact mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun e x)

theorem disjoint (s : L.I → L.T →* D.Class (L.Basis × R))
    (hs : ∀ i j, s i (cycle L.distinct j) = L.item D f R i j) :
    Pairwise fun i j => ∀ x y, Commute (s i x) (s j y) := by
  intro i j hij x y
  apply L.commutes (s j) _ _ y
  intro t
  apply Commute.symm
  apply L.commutes (s i) _ _ x
  intro r
  rw [hs,hs]
  exact L.item_commute D f hij.symm _ _

end GI.Auxiliary.SingleExponential.Central.Layer
