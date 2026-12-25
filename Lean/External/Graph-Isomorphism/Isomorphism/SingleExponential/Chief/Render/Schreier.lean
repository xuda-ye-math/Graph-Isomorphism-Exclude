module

public import Isomorphism.SingleExponential.Chief.Render.Membership

@[expose] public section

/-!
# The exact Schreier list of the mixed subgroup
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

open Mixed.EvaluationRAM.Header Mixed LabelScheme

open GI.Position.Batches GI.FiniteAlgebra.Transport GI.RAM.First.Affine.Chart

attribute [local irreducible] Frame.Chief.letterCount

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row)

abbrev checks := chosen (z.atom r).labels (z.atom r).J (z.atom r).f (z.atom r).u

theorem checks_iff (g : (z.atom r).group) :
    z.checks r g = true ↔ g ∈ (z.atom r).subgroup :=
  chosen_iff _ _ _ _ _

theorem big_length : (z.atom r).bigList.length = Fintype.card (z.atom r).Big := by
  have nd : (z.atom r).bigList.Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup nd,
    Finset.eq_univ_of_forall (s := (z.atom r).bigList.toFinset)
      (fun a => List.mem_toFinset.mpr ((z.atom r).bigList_full a)),Finset.card_univ]

theorem branchCost : branchCap (z.atom r).Big ≤ z.M.dimension ^ 838 :=
  branchCap_bound (d := d) (z.atom r).labels
    ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans z.C.active_count)
    (z.atom r).large_test (z.atom r).retained (z.atom r).costDim_prod

theorem limit : (z.atom r).subgroup.index ≤ branchCap (z.atom r).Big :=
  branch_index _ _ _ _

abbrev smallGens :=
  smallGenerators (z.atom r).subgroup (z.checks r) (z.checks_iff r)
    (z.atom r).gens (branchCap (z.atom r).Big)

private theorem listed {G T : Type} [Group G] (H : Subgroup G) (v : List G)
    (h : listGroup v = H) (f : G → T) :
    (asMembers H v h).map (fun a => f a.val) = v.map f := by
  rw [asMembers,List.map_map]
  exact List.attach_map_val (f := f)

theorem mapped (g : (z.atom r).group) :
    (z.evalCell r g).D.gens.map (z.subAct r) = (z.smallGens r).map (z.rowAct r) := by
  let v := z.smallGens r
  let t := (z.atom r).subgroup
  have h : listGroup v = t :=
    (smallGenerators_spec _ _ _ _ _ (z.atom r).generated (z.limit r)).1
  exact listed t v h (z.rowAct r)

end Point

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

namespace Parsed

variable (h : Parsed Γ z r)
include h

theorem limit : Num Γ (fun i => branchCap ((z i).atom (r i)).Big) := by
  have n := h.big.count.congr fun i => (z i).big_length (r i)
  have b := Cap.fixed_power h.shown.data.dimension 838
  have lef : ∀ i, (Fintype.card ((z i).atom (r i)).Big).factorial ≤ (z i).M.dimension ^ 838 :=
    fun i => (Nat.le_mul_of_pos_right _ (by positivity : 0 <
      2 ^ (70 * Fintype.card ((z i).atom (r i)).Big))).trans ((z i).branchCost (r i))
  have lep : ∀ i, 2 ^ (70 * Fintype.card ((z i).atom (r i)).Big) ≤ (z i).M.dimension ^ 838 :=
    fun i => (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans ((z i).branchCost (r i))
  exact ((Locate.Branch.factorial b n).congr (fun i => min_eq_right (lef i))).mul
    ((Cap.capped b ((Num.const _ 70).mul n)).congr (fun i => min_eq_right (lep i)))

theorem schreier
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i)))) :
    PermList Γ (fun i => ((z i).smallGens (r i)).map ((z i).rowAct (r i))) :=
  Solvable.Selection.small_word (fun i => ((z i).atom (r i)).subgroup)
    (fun i => (z i).rowAct (r i)) (fun i => ((z i).atom (r i)).gens)
    (fun i => (z i).checks (r i)) (fun i => (z i).checks_iff (r i))
    h.shown.data.degree h.limit s (fun i => (z i).limit (r i)) h.matchesCosets

theorem actualGens
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (g : ∀ i, ((z i).atom (r i)).group) :
    PermList Γ (fun i => ((z i).evalCell (r i) (g i)).D.gens.map ((z i).subAct (r i))) :=
  Word.congr (h.schreier s) fun i =>
    congrArg (Codec.permutation _).list.put ((z i).mapped (r i) (g i)).symm

end Parsed

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
