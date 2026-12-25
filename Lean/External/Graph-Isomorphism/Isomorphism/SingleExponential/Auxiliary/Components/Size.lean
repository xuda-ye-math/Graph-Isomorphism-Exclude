module

public import GIMachine.Auxiliary.SingleExponential.Components.Restrict
public import Isomorphism.SingleExponential.Auxiliary.Components.Packet
public import Isomorphism.SingleExponential.Auxiliary.Double.Size

@[expose] public section

/-!
# Size of a translated orbit entry

The square of the intermediate charge controls the parent dimension.
An orbit of paths may use an endomorphism algebra on several copies
of a corner of the ambient space. The twelfth power covers its storage.
The charged dimension of the recursive call is unchanged.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double

def entries : Double.OrbitEntry Pending where
  task p := p.e.read
  parent := Pending.parent
  orbit := Pending.orbit
  ht := Pending.ht
  small := Pending.small
  payload p := p.e.payload
  env p := p.e.p

namespace Pending

variable (q : Pending)

abbrev volume := Adaptive.volume (entries.pending q) (entries.env q)

theorem floor : 2 ≤ q.volume := Nat.le_add_left _ _

theorem bound : q.e.degree + 1 ≤ q.volume := by
  change (entries.pending q).degree + 1 ≤ _
  unfold volume Adaptive.volume
  omega

theorem prime : q.e.p + 1 ≤ q.volume := by
  change entries.env q + 1 ≤ _
  unfold volume Adaptive.volume
  omega

theorem width : q.e.ambient.1 ≤ (q.volume^6)^4 := by
  have h : (entries.pending q).M ≤ q.volume := by unfold volume Adaptive.volume; omega
  calc
    _ ≤ q.parent^12 := q.room
    _ ≤ ((entries.pending q).M^2)^12 := Nat.pow_le_pow_left (entries.storage q).le 12
    _ ≤ (q.volume^2)^12 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h 2) 12
    _ = _ := by rw [← pow_mul,← pow_mul]

private theorem basis_bound {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (b : IndexedBasis F V) (c : IndexedBasis F W)
    (f : V →ₗ[F] W) (hf : Function.Injective f) : b.1 ≤ c.1 := by
  let := Module.Finite.of_basis c.2
  have h := LinearMap.finrank_le_finrank_of_injective hf
  simpa only [finrank_eq_card_basis b.2,finrank_eq_card_basis c.2,Fintype.card_fin] using h

set_option maxHeartbeats 400000 in
theorem data_size : q.e.payload.length ≤ q.volume ^ 112 := by
  have h := q.floor
  have sq : q.volume ≤ q.volume^6 := Tables.Size.up h (Tables.Size.one le_rfl) (by decide : 1 ≤ 6)
  have h2 := h.trans sq
  have hp := ((Nat.le_succ _).trans q.prime).trans sq
  have n := q.width
  have cs := (Affine.Radical.basisTests_length q.e.ambient.2).le.trans n
  have prime : (Codec.nat.put q.e.p).length ≤ q.volume^1 := by
    rw [Codec.nat_length,pow_one]
    exact q.prime
  have table := (Size.table h2 hp q.e.ambient.2 n).trans_eq (pow_mul q.volume 6 16).symm
  have algebra := Size.joined h prime table
  have vec (x : q.e.W) := (Size.vector h2 hp _ cs x).trans_eq (pow_mul q.volume 6 6).symm
  have values := Size.joined h (vec q.e.x.val) (vec q.e.y.val)
  have mx (xs : List q.e.W) (hx : xs.length ≤ (q.volume^6)^4) :
      (q.e.matrix xs).length ≤ q.volume^66 :=
    (Size.matrix h2 hp _ cs _ hx).trans_eq (pow_mul q.volume 6 11).symm
  have sub (V : Submodule q.e.F q.e.W) (b : IndexedBasis q.e.F V) :
      b.1 ≤ (q.volume^6)^4 :=
    (basis_bound b q.e.ambient V.subtype V.subtype_injective).trans n
  have v := mx q.e.vRows (by rw [Entry.vRows,List.length_map,List.length_finRange]; exact sub _ _)
  have u := mx q.e.uRows (by rw [Entry.uRows,List.length_map,List.length_finRange]; exact sub _ _)
  have l := mx q.e.lRows (by rw [Entry.lRows,List.length_map,List.length_finRange]; exact sub _ _)
  have spaces := Size.joined h v (Size.joined h u l)
  have a := mx q.e.aRows (by
    rw [Entry.aRows,List.length_map,List.length_finRange]
    exact (basis_bound q.e.aBasis q.e.ambient q.e.P.coeff.val.toLinearMap Subtype.val_injective).trans n)
  have b := mx q.e.bRows (by
    rw [Entry.bRows,List.length_map,List.length_finRange]
    exact (basis_bound q.e.bBasis q.e.ambient q.e.R.coeff.val.toLinearMap Subtype.val_injective).trans n)
  have coefficients := Size.joined h a b
  have hl := q.e.length.trans (Nat.pow_le_pow_left ((Nat.le_succ _).trans q.bound) 2)
  have labels := Tables.Size.list (Codec.permutation q.e.degree) (q.e.listed.map q.e.u) h
    ((List.length_map (f := q.e.u) (as := q.e.listed)).le.trans hl) (by decide : 1 ≤ 2)
    (fun g _ => Tables.Size.permutation q.bound g)
  have length := Tables.Size.up h2 (Tables.Size.one (Tables.Size.up h hl (by decide : 2 ≤ 6)))
    (by decide : 1 ≤ 4)
  have p := mx q.e.pRows ((List.length_map (f := fun g => (q.e.P.lift g).val)
    (as := q.e.listed)).le.trans length)
  have r := mx q.e.rRows ((List.length_map (f := fun g => (q.e.R.lift g).val)
    (as := q.e.listed)).le.trans length)
  have actions := Size.joined h labels (Size.joined h p r)
  exact Tables.Size.up h (Size.joined h (Size.joined h algebra values)
    (Size.joined h (Size.joined h spaces coefficients) actions)) (by decide : _ ≤ 112)

end Pending

theorem entries_size (q : Pending) :
    (entries.payload q).length ≤ Adaptive.volume (entries.pending q) (entries.env q) ^ 112 :=
  q.data_size

end GI.RAM.Auxiliary.SingleExponential.Components
