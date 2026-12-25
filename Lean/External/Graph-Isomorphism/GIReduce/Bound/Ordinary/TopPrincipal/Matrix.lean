module

public import GIReduce.Bound.Ordinary.TopPrincipal.Entry
public import GIReduce.Bound.Ordinary.Elementary.Available
public import GIReduce.Bound.Ordinary.Linked.Validate

@[expose] public section

/-!
# Lifting the homogeneous replies into a numbered ambient table

Each lifted cell has the same number of generators as its source.
Arbitrary replies are clipped before use. The compatibility check is
a finite test, so incorrect replies cannot supply an invalid table
to the subsequent reduction.
-/

namespace GI.Vector.Affine.Frame.Restriction

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Faithful

variable {p d s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    (C : N.Restriction)

theorem bounds (h : N.Bounds s) : C.child.Bounds s := by
  refine ⟨h.large,h.characteristic,h.degree,C.narrow.trans h.width,?_,C.short.trans ?_⟩
  · rw [C.points]
    exact h.points
  exact max_le h.gens ((Nat.pow_le_pow_left h.degree 2).trans_eq (pow_mul _ 6 2).symm)

theorem group_bound (hg : GammaHat d N.G) : GammaHat d C.child.G :=
  GammaHat.of_injective C.embed C.faithful hg

theorem order_bound : Nat.clog 2 (Nat.card C.child.G) ≤ Nat.clog 2 (Nat.card N.G) :=
  Nat.clog_mono_right _ (Nat.card_le_card_of_injective C.embed C.faithful)

variable [DecidableEq P]

abbrev Grid := (C.Row × C.Row) → C.child.Clipped

def liftCell (i j : C.Row) (z : C.child.Clipped) : N.Clipped where
  data := Dispatch.Result.shift ((MulAut.conj (C.rep i)⁻¹).toMonoidHom.comp C.embed)
    ((C.rep i)⁻¹ * C.rep j) z.data
  short := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [List.length_map]
    exact z.short _ ha

theorem lift_image (i j : C.Row) (z : C.child.Clipped) :
    answers (C.liftCell i j z).data = C.enter i j '' answers z.data := by
  rw [liftCell,Dispatch.Result.shift_exact]
  have he (g : C.child.G) :
      (MulAut.conj (C.rep i)⁻¹).toMonoidHom.comp C.embed g *
        ((C.rep i)⁻¹ * C.rep j) = C.enter i j g := by
    change MulAut.conj (C.rep i)⁻¹ (C.embed g) * ((C.rep i)⁻¹ * C.rep j) = _
    rw [MulAut.conj_apply,enter]
    group
  exact congrArg (fun f => f '' answers z.data) (funext he)

variable (v u : N.V) (M : C.Grid)

def GoodGrid : Prop :=
  ∀ i j, answers (M (i,j)).data =
    {g | C.child.action.act g (C.row v i) = C.row u j}

def entries (i j : C.Row) : N.Raw := (C.liftCell i j (M (i,j))).data

theorem exact_entries (h : C.GoodGrid v u M) :
    Tables.entries (C.entries M) = C.vectorTable v u := by
  funext i j
  change answers (C.liftCell i j (M (i,j))).data = _
  rw [C.lift_image,h]
  ext g
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨C.enter_moves i j k,by rw [C.route_enter]; exact hk⟩
  intro hg
  exact ⟨C.route i g,hg.2,C.enter_route hg.1⟩

variable (hg : GammaHat d N.G)

def passes := Linked.validate (N.available hg) C.outer (C.entries M)

theorem pass_of_good (h : C.GoodGrid v u M) : C.passes M hg = true := by
  rw [passes,Linked.validate_iff,C.exact_entries v u M h]
  exact C.vector_compatible v u

def checked (hp : C.passes M hg = true) : Tables.Input N.G :=
  Linked.checked (N.available hg) C.outer (C.entries M) hp

theorem small (h : N.Bounds s) (hp : C.passes M hg = true) :
    N.SmallTable s (C.checked M hg hp) :=
  ⟨C.bound.trans h.dimension,fun i j => (C.liftCell i j (M (i,j))).short⟩

theorem checked_exact (hs : N.action.Simple) (h : C.GoodGrid v u M)
    (hp : C.passes M hg = true) :
    (C.checked M hg hp).solutions = {g | N.action.act g v = u} := by
  change Matches C.outer (Tables.entries (C.entries M)) = _
  rw [C.exact_entries v u M h,C.vector_matches v u hs]

end GI.Vector.Affine.Frame.Restriction
