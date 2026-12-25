module

public import GIMachine.Auxiliary.SingleExponential.Components.Entry
public import Isomorphism.SingleExponential.Auxiliary.Double.Packet

@[expose] public section

/-!
# Coordinates of a moving component

A single prime-field basis encodes the ambient multiplication, every
subspace and both endpoint lifts. The compressed permutation list is
also the index list of both lift matrices, including repeated values.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double

namespace Entry

variable (e : Entry)

abbrev u : e.G →* Perm e.degree := Adaptive.action e.read

theorem faithful : Function.Injective e.u := Adaptive.faithful e.read

abbrev columns := (Coordinates.fromBasis e.ambient.2).tests
abbrev vector (x : e.W) := Elimination.row e.columns x
abbrev matrix (l : List e.W) := Elimination.rows e.columns l
abbrev table := Affine.Radical.table e.ambient.2

def vRows := (List.finRange e.vBasis.1).map fun i => (e.vBasis.2 i).val
def uRows := (List.finRange e.uBasis.1).map fun i => (e.uBasis.2 i).val
def lRows := (List.finRange e.lBasis.1).map fun i => (e.lBasis.2 i).val
def aRows := (List.finRange e.aBasis.1).map fun i => (e.aBasis.2 i).val
def bRows := (List.finRange e.bBasis.1).map fun i => (e.bBasis.2 i).val

def pRows := e.listed.map fun g => (e.P.lift g).val
def rRows := e.listed.map fun g => (e.R.lift g).val

abbrev labels := (Codec.permutation e.degree).list.put (e.listed.map e.u)

def algebra := join (Codec.nat.put e.p) e.table
def values := join (e.vector e.x.val) (e.vector e.y.val)
def spaces := join (e.matrix e.vRows) (join (e.matrix e.uRows) (e.matrix e.lRows))
def coefficients := join (e.matrix e.aRows) (e.matrix e.bRows)
def actions := join e.labels (join (e.matrix e.pRows) (e.matrix e.rRows))

def payload := join (join e.algebra e.values)
  (join (join e.spaces e.coefficients) e.actions)

end Entry

structure Read {α : Type} (Γ : Formula.Context α) (e : α → Entry) : Prop where
  prime : Num Γ (fun i => (e i).p)
  table : Word Γ (fun i => (e i).table)
  source : Word Γ (fun i => (e i).vector (e i).x.val)
  target : Word Γ (fun i => (e i).vector (e i).y.val)
  space : Word Γ (fun i => (e i).matrix (e i).vRows)
  right : Word Γ (fun i => (e i).matrix (e i).uRows)
  left : Word Γ (fun i => (e i).matrix (e i).lRows)
  first : Word Γ (fun i => (e i).matrix (e i).aRows)
  second : Word Γ (fun i => (e i).matrix (e i).bRows)
  labels : PermList Γ (fun i => (e i).listed.map (e i).u)
  pLifts : Word Γ (fun i => (e i).matrix (e i).pRows)
  rLifts : Word Γ (fun i => (e i).matrix (e i).rRows)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : α → Entry}

theorem Read.payload (h : Read Γ e) : Word Γ (fun i => (e i).payload) :=
  join_word (join_word (join_word h.prime.put h.table) (join_word h.source h.target))
    (join_word (join_word (join_word h.space (join_word h.right h.left)) (join_word h.first h.second))
      (join_word h.labels (join_word h.pLifts h.rLifts)))

theorem Read.of_payload (h : Word Γ (fun i => (e i).payload)) : Read Γ e := by
  unfold Entry.payload Entry.algebra Entry.values Entry.spaces Entry.coefficients Entry.actions at h
  obtain ⟨first,rest⟩ := read_join h
  obtain ⟨algebra,values⟩ := read_join first
  obtain ⟨prime,table⟩ := read_join algebra
  obtain ⟨source,target⟩ := read_join values
  obtain ⟨spaces,group⟩ := read_join rest
  obtain ⟨spaces,coeff⟩ := read_join spaces
  obtain ⟨v,sides⟩ := read_join spaces
  obtain ⟨u,l⟩ := read_join sides
  obtain ⟨a,b⟩ := read_join coeff
  obtain ⟨labels,lifts⟩ := read_join group
  obtain ⟨p,r⟩ := read_join lifts
  exact ⟨(prime.length.sub (Num.const _ 1)).congr (fun _ => by simp),
    table,source,target,v,u,l,a,b,labels,p,r⟩

theorem Read.pull (h : Read Γ e) (f : β → α) (a : Γ.Key → Δ.Key)
    (ha : ∀ k i, Δ.val (a k) i = Γ.val k (f i)) : Read Δ (e ∘ f) :=
  .of_payload (h.payload.pull f a ha)

theorem Read.liftFin (h : Read Γ e) (m : α → ℕ) : Read (Γ.bindFin m) (e ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

end GI.RAM.Auxiliary.SingleExponential.Components
