module

public import Isomorphism.SingleExponential.Auxiliary.Double.Packet
public import GIMachine.Quartic.Affine.Nonunit.Table
public import GIMachine.Quartic.Affine.Operators.Constants
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Reading the ordered algebra and vector data

The prime-field dimensions are the numbers of matrix columns and
actions. Native dimensions are recovered by exact division by the
extension degree. The three multiplication tables determine products
and identities in their displayed coordinates.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Job}

structure Read (Γ : Formula.Context α) (x : α → Job) : Prop where
  prime : Num Γ (fun i => (x i).p)
  extension : Num Γ (fun i => (x i).k)
  fieldTable : Word Γ (fun i => (x i).fieldTable)
  source : Word Γ (fun i => (x i).vector (x i).q.source)
  target : Word Γ (fun i => (x i).vector (x i).q.target)
  firstTable : Word Γ (fun i => (x i).leftTable)
  first : Word Γ (fun i => series (x i).left)
  secondTable : Word Γ (fun i => (x i).rightTable)
  second : Word Γ (fun i => series (x i).right)
  labels : PermList Γ (fun i => (x i).listed.map (x i).u)
  lifts : Word Γ (fun i => (x i).lifts)

private theorem number {n : α → ℕ} (h : Word Γ (fun i => Codec.nat.put (n i))) : Num Γ n :=
  (h.length.sub (Num.const _ 1)).congr fun _ => by simp

theorem Display.read (h : Display Γ x) : Read Γ x := by
  have d := h.data
  unfold Job.payload Job.scalarData Job.vectors Job.firstData Job.secondData Job.groupData at d
  obtain ⟨raw,more⟩ := read_join d
  obtain ⟨field,vectors⟩ := read_join raw
  obtain ⟨prime,tab⟩ := read_join field
  obtain ⟨k,t⟩ := read_join tab
  obtain ⟨left,right⟩ := read_join vectors
  obtain ⟨rings,group⟩ := read_join more
  obtain ⟨a,b⟩ := read_join rings
  obtain ⟨ta,fa⟩ := read_join a
  obtain ⟨tb,fb⟩ := read_join b
  obtain ⟨letters,lifts⟩ := read_join group
  exact ⟨number prime,number k,t,left,right,ta,fa,tb,fb,letters,lifts⟩

namespace Read

variable (h : Read Γ x)
include h

theorem payload : Word Γ (fun i => (x i).payload) :=
  join_word (join_word (join_word h.prime.put (join_word h.extension.put h.fieldTable))
    (join_word h.source h.target))
    (join_word (join_word (join_word h.firstTable h.first) (join_word h.secondTable h.second))
      (join_word h.labels h.lifts))

theorem pull (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ a i, Δ.val (k a) i = Γ.val a (e i)) : Read Δ (x ∘ e) :=
  ⟨h.prime.pull e k he,h.extension.pull e k he,h.fieldTable.pull e k he,
    h.source.pull e k he,h.target.pull e k he,h.firstTable.pull e k he,h.first.pull e k he,
    h.secondTable.pull e k he,h.second.pull e k he,Word.pull h.labels e k he,h.lifts.pull e k he⟩

theorem liftFin (m : α → ℕ) : Read (Γ.bindFin m) (x ∘ Sigma.fst) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem width : Num Γ (fun i => (x i).n) :=
  (Elimination.width (cs := fun i => (x i).columns) (x := fun i => (x i).q.source)
    h.source).congr fun i => (x i).basis_width

theorem first_size : Num Γ (fun i => (x i).m) := series_count (f := fun i => (x i).left) h.first

theorem second_size : Num Γ (fun i => (x i).l) := series_count (f := fun i => (x i).right) h.second

theorem dimension : Num Γ (fun i => (x i).read.M) :=
  h.width.congr fun i => (x i).dimension_eq.symm

theorem field : Nonunit.Visible Γ (fun i => (x i).e) :=
  Nonunit.of_table _ h.prime h.extension h.fieldTable

theorem algebra : Nonunit.Visible Γ (fun i => (x i).a) :=
  Nonunit.of_table _ h.prime h.first_size h.firstTable

theorem other : Nonunit.Visible Γ (fun i => (x i).c) :=
  Nonunit.of_table _ h.prime h.second_size h.secondTable

theorem native : Num Γ (fun i => (x i).q.n) :=
  (Atom.Prime.divide h.width h.extension).congr fun i => Nat.mul_div_cancel _ (x i).positive_degree

theorem leftSize : Num Γ (fun i => (x i).q.m) :=
  (Atom.Prime.divide h.first_size h.extension).congr fun i =>
    Nat.mul_div_cancel _ (x i).positive_degree

theorem rightSize : Num Γ (fun i => (x i).q.l) :=
  (Atom.Prime.divide h.second_size h.extension).congr fun i =>
    Nat.mul_div_cancel _ (x i).positive_degree

theorem env : Num Γ (fun i => (x i).env) := by
  have square := Cap.fixed_power h.dimension 2
  exact (h.prime.add (h.first_size.sub square)).add (h.second_size.sub square)

end Read

end GI.RAM.Auxiliary.SingleExponential.Double
