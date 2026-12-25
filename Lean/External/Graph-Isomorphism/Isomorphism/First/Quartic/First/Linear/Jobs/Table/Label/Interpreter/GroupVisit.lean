module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Certificate

@[expose] public section

/-!
# The trace of a grouping

Low-side traces run in the Cartesian order of the quotient sides.
Their compact answers form the high-side rectangle. The total bound
uses the volume inequality for the fibres.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

open GI.RAM.First.Quartic.Restriction

variable (D : Problem) {M N K : Subgroup D.H} {n : ℕ}

set_option maxHeartbeats 680000 in
theorem Covers.group (name : Label.Name N) (le : M ≤ N)
    (low : Scheme D.H M N) (high : Scheme D.H N K)
    (il : Covers D n low) (ih : Covers D n high) :
    Covers D n (.group name le low high) := by
  intro hb hh ha I J _ _ L B c hl hr hc
  let := name.member D.S
  have hn := hb.1
  have hp := hb.2
  have hx := entry_size D (.group name le low high) hb hh ha L B c hl hr hc
  have hL := L.original_bound (.group name le low high) hl
  have hB := B.original_bound (.group name le low high) hr
  rw [LabelScheme.profile] at ha
  obtain ⟨hd,hlow,hhigh⟩ := group_parts ha
  rw [Scheme.expansion] at hl hr
  let z : Grouping D := ⟨I,J,L,B,c,N,name,
    LabelScheme.profile D.base low,LabelScheme.profile D.base high⟩
  let jobs := (L.groups N).rows ×ˢ (B.groups N).rows
  let x := fun ij : I × J => rect D.base (L.fiber N ij.1) (B.fiber N ij.2) c
  let job := fun i j => worker D low (L.fiber N i) (B.fiber N j) c
  let y := fun ij : I × J => wire D ((job ij.1 ij.2).run D.x.f)
  let q := fun ij : I × J => (job ij.1 ij.2).requests D.x.f
  let v := fun ij : I × J => (L.fiber N ij.1).volume (B.fiber N ij.2)
  have count : jobs.length ≤ n^2 := by
    unfold jobs
    rw [List.length_product,pow_two]
    exact Nat.mul_le_mul ((L.group_count N).trans hL) ((B.group_count N).trans hB)
  have saved : z.saved.length ≤ 11*n+7+n^15 :=
    group_saved_size hh hhigh hd (rect_size D.base L B c hn hp hL hB hc) hp
  have size := batch_size x y jobs saved (template_size hh hlow) count
    (fun ij _ => rect_size D.base _ _ c hn hp ((L.fiber_count N ij.1).trans hL)
      ((B.fiber_count N ij.2).trans hB) hc)
    (fun ij _ => reply_size D low hb (L.fiber N ij.1) (B.fiber N ij.2) c)
  have each (ij : I × J) (_ : ij ∈ jobs) :
      Trace (steps D) (GI.RAM.First.Quartic.LabelStack.width n)
        (start (template (header D) z.low ++ x ij)) (y ij) (q ij) (price n low.nodes (v ij)) := by
    rw [template_append]
    exact il hb hh hlow (L.fiber N ij.1) (B.fiber N ij.2) c
      ((Nat.mul_le_mul (L.fiber_count N ij.1) (le_max_left _ _)).trans hl)
      ((Nat.mul_le_mul (B.fiber_count N ij.2) (le_max_left _ _)).trans hr) hc
  have grid := tabulate_small (L.groups N) (B.groups N) job D.x.f
    (fun i _ j _ => low.compact D.S D.x.r D.x.t D.hd D.x.f (L.fiber N i) (B.fiber N j) c)
  have second := ih hb hh hhigh (L.groups N) (B.groups N) _
    ((Nat.mul_le_mul (L.group_count N) (le_max_right _ _)).trans hl)
    ((Nat.mul_le_mul (B.group_count N) (le_max_right _ _)).trans hr) grid
  have cert := grouping (E := enter D) (F := finish D) (u := x) (v := y) (w := v)
    (l := q) (a := low.nodes) (b := high.nodes) hn (L.volume_pos B) hx count
    (L.fibers_volume B N) (L.grouped_volume B N) size z.begin_step (z.high_batch job) each second
  rw [worker,Scheme.run,groupStep,Query.run,Query.requests,Query.run_bind,Query.requests_bind,
    Scheme.nodes]
  rw [table_requests D (L.groups N) (B.groups N) job]
  exact cert

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

