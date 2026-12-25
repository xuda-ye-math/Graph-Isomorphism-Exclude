module

public import GIReduce.Bound.Ordinary.Elementary.CellTable
public import GIReduce.Vector.Affine.Assembly.Power

@[expose] public section

/-!
# Accounting for all cells of a nonprincipal table

Each ordered pair pays its own factor listing, local position
requests, chart generators and paired kernel list. Even a fresh
recognition at every pair fits one fixed power. This counts
structural operations, separately from the table reduction.
-/

noncomputable section

namespace GI.Vector.Affine.Job.Seed

open GI.Faithful GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables

variable {p d a s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed} {i : w.Index}

namespace Chart

variable (C : w.Chart i)

theorem kernel_length : C.lifts.kernel.length ≤ (w.localGens i).length +
    (C.n + Fintype.card P)*(Fintype.card P + C.n) :=
  Lifts.kernelList_length (N.numbered.toPerm.comp (w.labels.stabilizer i).subtype) (MonoidHom.id _)
    (N.numberedDomain.faithful.comp (w.labels.stabilizer i).subtype_injective) _ _

theorem pull_length {v u : w.system.Component i} (r : C.Reply v u)
    {z : GeneratorCoset (w.labels.stabilizer i)} (hz : C.pull r = some z) :
    z.generators.length ≤ C.n^2 + C.lifts.kernel.length := by
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hz
  rw [Lifts.pull,List.length_append,List.length_map]
  exact Nat.add_le_add_right (r.short b hb) _

end Chart

def chartPower (a : ℕ) := 64 * max 33 a

def pairPower (a : ℕ) :=
  max (max (max 1 listingExponent + 1) (1 + letterExponent) + 1)
    (max (2 * 6) (max (2 * chartPower a)
      (max 12 ((max (chartPower a) 6 + 1) + (max 6 (chartPower a) + 1)) + 1) + 1) + 1) + 1

namespace Service

variable (L : Service a w i) (j : w.Index)

def cellFee := (1 + L.listed + L.requests 0 (w.aim i j)) +
  ((w.localGens i).length + (L.chart.n^2 + L.chart.lifts.kernel.length))

theorem cell_price (hd : 5 ≤ d) (hz : N.Bounds s) :
    L.cellFee j ≤ projectedCap d s ^ pairPower a := by
  have hx : s ≤ projectedCap d s := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have h := hz.large
  have h₂ : 2 ≤ projectedCap d s := by omega
  have hf : (Scales.mk d).F ≤ projectedCap d s := Nat.le_mul_of_pos_right _ (by omega)
  have hl := L.listing.trans (listing_le hz.large hz.degree)
  have hr := (L.bound 0 (w.aim i j)).trans
    (Size.mul (Size.one h₂) ((letter_le d).trans (Nat.pow_le_pow_left hf _)))
  have hc : L.chart.n ≤ projectedCap d s ^ chartPower a := by
    rw [chartPower,pow_mul]
    exact L.degree.trans (Nat.pow_le_pow_left (((Scales.mk d).P_le_F_pow
      ((by decide : 2 ≤ 5).trans hd)).trans (Nat.pow_le_pow_left hf _)) _)
  have hp := hz.degree.trans (Nat.pow_le_pow_left hx _)
  have hg := (w.localGens_length i).trans (Nat.pow_le_pow_left hp _)
  rw [← pow_mul] at hg
  have hk := L.chart.kernel_length.trans (Size.plus h₂ hg
    (Size.mul (Size.plus h₂ hc hp) (Size.plus h₂ hp hc)))
  have hc₂ := Nat.pow_le_pow_left hc 2
  rw [← pow_mul,Nat.mul_comm (chartPower a)] at hc₂
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂ (Size.one (by omega)) hl) hr)
    (Size.plus h₂ hg (Size.plus h₂ hc₂ hk))

end Service

variable (w) (h : Simple.ExceptionalAut.{0} d a) (hs : N.action.Simple)
    (hn : ¬ Principal N.action x.f)

def fullFee := ∑ i : w.Row, ∑ j : w.Row,
  (w.service (w.index.symm i) h hs hn).cellFee (w.index.symm j)

theorem full_price (hd : 5 ≤ d) (hz : N.Bounds s) :
    w.fullFee h hs hn ≤ projectedCap d s ^ (12 + pairPower a) := by
  have hx : s ≤ projectedCap d s := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  have hn' := (w.row_bound hs hn).trans (hz.dimension.trans (Nat.pow_le_pow_left hx _))
  have hb := Nat.pow_le_pow_left hn' 2
  rw [← pow_mul] at hb
  apply le_trans _ (Size.mul hb (le_refl _))
  have hc (i j : w.Row) :=
    (w.service (w.index.symm i) h hs hn).cell_price (w.index.symm j) hd hz
  simpa only [fullFee,Finset.sum_const,Finset.card_univ,Row,Fintype.card_fin,
    smul_eq_mul,sq,Nat.mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => hc i j)

end GI.Vector.Affine.Job.Seed
