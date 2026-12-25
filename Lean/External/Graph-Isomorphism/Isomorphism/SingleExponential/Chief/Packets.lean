module

public import Isomorphism.SingleExponential.Chief.Point
public import GIReduce.Bound.Enumeration.Ordinary.Relative.Price
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Scalar.Finish

@[expose] public section

/-!
# Chief packets on a relative cover

The original numbering suffices to construct the packet and finish the
returned generators. A quotient whose kernel acts trivially on vectors
sees every row and every fiber of a nonempty entry.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Homogeneous GI.SingleExponential
open GI.Faithful.Ordinary.TopPrincipal GI.Bound

private theorem relativeDisplay {d p m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m}
    (v : Descent.View M u) (t : Tables.Input M.G) :
    TablePacket.display u M.gens t = t.packet (Relative.presentation M) := by
  have he := v.size
  subst m
  rw [← v.numbered_eq]
  rfl

private theorem relativeReply {d p m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m}
    (v : Descent.View M u) (a : M.Raw) :
    Solvable.reply (Relative.presentation M).action a = Solvable.reply u a := by
  have he := v.size
  subst m
  rw [← v.numbered_eq]
  rfl

variable {β : ℕ} [GI.SingleExponential.Cells β]

namespace Point

variable {d n : ℕ} (z : Point d)

theorem fixedKernel : z.M.action.left.ker ≤ z.grid.action.toPerm.ker :=
  z.C.singleExponentialTable_fixed z.hd z.main

theorem visible {L : Type} [Group L] (μ : z.M.G →* L) (hk : μ.ker ≤ z.M.action.left.ker) :
    GI.Vector.Homogeneous.Terminal.Visible μ z.grid :=
  GI.Vector.Homogeneous.Terminal.Principal.visible z.engine z.y μ hk (hk.trans z.fixedKernel)

abbrev area := GI.Vector.Homogeneous.Terminal.Principal.Enumeration.size

theorem measure (h : z.M.Bounds n) :
    z.grid.measure (Relative.presentation z.M) ≤ area.eval (requestScale d) n :=
  GI.Vector.Homogeneous.Terminal.Principal.Enumeration.measure z.engine h z.y

def perCell := (cellPrice 6).plus ⟨0,2409⟩

def localWork := ((Monomial.mk 0 1585).product perCell).plus ⟨0,1600⟩

set_option exponentiation.threshold 4096 in
theorem cell_limit (h : z.M.Bounds n) :
    cellLimit β d z.M.dimension + z.engine.chart.allowance ≤ perCell.eval (workScale d) n := by
  have h₂ := (by decide : 2 ≤ 16).trans h.large
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
  refine Nat.add_le_add (cellLimit_le h₂ h.dimension) ?_
  rw [Monomial.eval,pow_zero,one_mul]
  exact GI.Vector.Homogeneous.Terminal.Principal.Enumeration.allowance z.engine h

set_option exponentiation.threshold 4096 in
theorem fee (hz : z.M.Bounds n) :
    Fourth.fee z.engine z.y ≤ localWork.eval (workScale d) n := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have h := Nat.add_le_add z.engine.limit (z.engine.entryWork_bound z.y)
  rw [Nat.add_comm _ (z.engine.calls * _),← Nat.succ_mul] at h
  rw [localWork]
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
  rw [Monomial.product_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  apply Nat.add_le_add _ (GI.Vector.Homogeneous.Terminal.Principal.Enumeration.overhead z.engine hz)
  exact h.trans (Nat.mul_le_mul (GI.Tables.Size.plus h₂
    (GI.Vector.Homogeneous.Terminal.Principal.Enumeration.cells z.engine hz)
    (GI.Tables.Size.one ((by decide : 1 ≤ 2).trans h₂))) (z.cell_limit hz))

end Point

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}

theorem Shown.relativePacket (w : Shown Γ z) (r : Renders) :
    Word Γ (fun i => (TablePacket.display (z i).u (z i).M.gens (z i).grid).encode) :=
  (r z w).display w.data.degree w.data.perms

theorem Shown.coverPacket (w : Shown Γ z) (r : Renders) :
    Word Γ (fun i => ((z i).grid.packet (Relative.presentation (z i).M)).encode) :=
  (w.relativePacket r).congr fun i => congrArg Tables.Packet.encode (relativeDisplay (z i).view _)

theorem Shown.finish (w : Shown Γ z) (a : ∀ i, (z i).M.Raw)
    (good : ∀ i, (z i).grid.Good (Fintype.card (z i).P) (a i))
    (answer : Word Γ (fun i => Solvable.reply (Relative.presentation (z i).M).action (a i))) :
    Word Γ (fun i => Solvable.reply (z i).u
      (GI.Vector.Affine.Frame.Coordinate.finish (z i).C.simple (z i).y (a i))) := by
  have hw : Word Γ (fun i => Solvable.reply (z i).u (a i)) :=
    answer.congr (fun i => relativeReply (z i).view (a i))
  refine Scalar.finish w.data (fun i => (z i).view) (fun i => (z i).C.simple)
    (fun i => (z i).y) w.left w.right a hw ?_ (fun i => (good i).2)
  intro i
  exact ((good i).1.trans ((z i).engine.solutions (z i).y)).le.trans
    ((z i).engine.chart.projective (z i).y)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
