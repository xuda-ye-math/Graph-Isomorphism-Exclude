module

public import GIE.Parameters.Degree
public import GIE.Anchors.Price

@[expose] public section

/-! # A charged check of a supplied triple on both graphs -/

noncomputable section
namespace GIE.Parameters

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Wire GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Labels GIE.Closure GIE.Boundary GIE.Pieces

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.LogSquared.Feedback GIE.Trees GIE.Anchors
open scoped Classical

variable {b t k s : α → ℕ} {f : α → Groups.Input}

theorem at_most (h : Num Γ n) (g : Num Γ m) : Truth Γ (fun i => n i ≤ m i) :=
  (Truth.less g h).neg.iff fun _ => not_lt

theorem maximum (h : Num Γ n) (g : Num Γ m) : Num Γ (fun i => max (n i) (m i)) :=
  (h.iteLt g g h).congr fun _ => by split <;> omega

theorem range_test (hn : Num Γ n) (ht : Num Γ t) (hb : Num Γ b) (hk : Num Γ k) :
    Truth Γ (fun i => Range (n i) (t i) (b i) (k i)) := by
  have a := at_most (.const Γ 5) ht
  have c := at_most ht (maximum (.const _ 5) hn)
  have e := at_most (.const Γ 1) hb
  have l := at_most hb ht
  have r := at_most (.const Γ 1) hk
  have u := at_most hk (maximum (.const _ 1) hn)
  exact ((a.both c).both ((e.both l).both (r.both u))).iff fun _ =>
    ⟨fun ⟨⟨a,c⟩,⟨e,l⟩,r,u⟩ => ⟨a,c,e,l,r,u⟩,
      fun x => ⟨⟨x.bound,x.upper⟩,⟨x.pos,x.fits⟩,x.first,x.last⟩⟩

theorem score_num (hn : Num Γ n) (ht : Num Γ t) (hk : Num Γ k) :
    Num Γ (fun i => score (n i) (t i) (k i)) :=
  (Cap.fixed_power (Cap.log_num (ht.add (.const _ 2))) 2).add
    (hk.mul (Cap.log_num (hn.add (.const _ 2))))

theorem capacity (hn : Num Γ n) (hk : Num Γ k) (hp : Num Γ (fun i => 2^s i))
    (v : ∀ i, k i * Nat.clog 2 (n i + 2) ≤ s i) :
    Num Γ (fun i => Anchors.span (n i) (k i)) :=
  Affine.Principal.Grade.power (hn.add (.const _ 1)) hk hp (fun _ => Nat.succ_pos _)
    (fun i => tuple_bound (v i))

theorem successful_test (a : Groups.Input.Known Γ f) (ht : Num Γ t) (hb : Num Γ b)
    (hk : Num Γ k) (v : Num Γ (fun i => Anchors.span (f i).r (k i)))
    (w : Num Γ (fun i => Anchors.span (f i).s (k i))) :
    Truth Γ (fun i => Successful (f i).G (f i).H (t i) (b i) (k i)) := by
  have l := (Groups.Input.bare_known a.r a.A).test hb ht hk v
  have r := (Groups.Input.bare_known a.s a.B).test hb ht hk w
  apply ((range_test a.order ht hb hk).both (l.both r)).iff
  intro i
  refine ⟨fun ⟨p,x,y⟩ => ⟨p,?_,?_⟩,fun q => ⟨q.toRange,?_,?_⟩⟩
  · exact (test_iff (Nat.ne_of_gt p.first)).mpr x
  · exact (test_iff (Nat.ne_of_gt p.first)).mpr y
  · exact (test_iff (Nat.ne_of_gt q.first)).mp q.left
  · exact (test_iff (Nat.ne_of_gt q.first)).mp q.right

end GIE.Parameters
