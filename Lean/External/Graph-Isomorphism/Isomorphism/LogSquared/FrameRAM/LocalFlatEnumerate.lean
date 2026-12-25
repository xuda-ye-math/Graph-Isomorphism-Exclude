module

public import Isomorphism.LogSquared.FrameRAM.LocalFlatCount

@[expose] public section

/-! # Computing arbitrary incidence rows of the subspace list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
variable {t : ∀ i, Flag.Index (a i).F (a i).V} {f : ∀ i, (a i).DualList}
open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)
open GI.LogSquared.Wide.Wire

abbrev Space.index (b : Space) (l : b.DualList) := Flag.enumerate l.rows l.all

namespace Paired
variable (d : Paired Γ f)
include d

theorem component (h : Num Γ (fun i => (f i).rows.length ^ (a i).dim))
    (j : ∀ i, Fin ((a i).index (f i)).n) (hj : Num Γ (fun i => (j i).val))
    (k : ∀ i, Fin (a i).dim) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => Roster.rank (f i)
      ((tuples (f i).rows (a i).dim).get (j i) (k i))) := by
  apply (ModelPlay.digit_num d.length d.toRead.dim h
    (fun i => List.length_pos_of_mem ((f i).all 0)) hj hk).congr
  intro i
  obtain ⟨u,eq,hit⟩ := ModelPlay.coordinate (f i).rows (a i).dim (j i) (k i)
  exact eq.symm.trans (((Roster.rank_at _ _).symm).trans (congrArg (Roster.rank (f i)) hit))

theorem member (h : Num Γ (fun i => (f i).rows.length ^ (a i).dim))
    (j : ∀ i, Fin ((a i).index (f i)).n) (hj : Num Γ (fun i => (j i).val))
    (x : ∀ i, (a i).V) (hx : Column Γ x) :
    Num Γ (fun i => bit (x i ∈ ((a i).index (f i)).row (j i))) := by
  let n := fun i => (a i).dim
  let y := fun i => (tuples (f i).rows (n i)).get (j i)
  have hy := (d.lift n).component (h.liftFin n) (fun z => j z.1) (hj.liftFin n)
    Sigma.snd (Num.finIndex Γ n)
  have read := d.vanishes (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun z => x z.1) (hx.liftFin n) (fun z => y z.1 z.2) hy
  exact (bit_forall (q := fun i k => y i k (x i) = 0) d.toRead.dim read).congr
    fun _ => congrArg bit (propext (Flag.mem_slice _ _).symm)

theorem index {r W : α → ℕ} (b : Allowance Γ r W) (h : ∀ i, (a i).width ≤ r i) :
    Indexed Γ (a := a) (fun i => (a i).index (f i)) := by
  have z := d.volume b h
  refine ⟨z.congr (fun _ => (tuples_size _ _).symm),?_⟩
  intro β Δ e inc j hj
  constructor
  intro γ Ξ k w x hx
  have l := Loaded.extend inc w
  exact (d.pull l).member (z.weaken l) (fun i => j (k i)) (hj.weaken w) x hx

end Paired
end Local

end Node

end GI.LogSquared.FrameRAM
end
