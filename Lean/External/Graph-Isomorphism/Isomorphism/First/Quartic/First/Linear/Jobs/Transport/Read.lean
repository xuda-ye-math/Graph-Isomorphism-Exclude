module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Cursor
public import Isomorphism.First.Quartic.First.Linear.Jobs.Vector

@[expose] public section

/-!
# Reading an auxiliary vector request

A single reader works for comparison calls, probes and recursive vector
calls. It leaves an arbitrary suffix untouched. The underlying module and
group index the verification statement, not the bits supplied to the
reader.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Transport

open GI.RAM.Formula GI.Vector.Homogeneous GI.Vector.Affine.Frame.VectorPair

structure Query where
  d : ℕ
  p : ℕ
  [prime : Fact p.Prime]
  P : Type
  [fin : Fintype P]
  [eq : DecidableEq P]
  N : GI.Vector.Affine.Frame.{0,0} p P d
  u : ℕ
  w : ℕ
  v : ℕ
  A : Relative N u w v
  measure : ℕ
  x : N.V
  y : N.V

attribute [instance] Query.prime Query.fin Query.eq

namespace Query

variable (q : Query)

abbrev n := Fintype.card q.P
abbrev header := [q.p,q.n,q.w,q.v]
abbrev points := q.N.points.map fun a => (q.N.number a).val
abbrev basis := linearRows q.N id
abbrev rows := q.N.gens.map (generator q.N q.A)
abbrev roots := q.A.roots.map (cover q.N)
abbrev source := record q.N q.x
abbrev target := record q.N q.y
abbrev word := vectorWord q.N q.A q.measure q.x q.y

end Query

namespace Cursor

def row : Cursor := unary.list.pair (unary.list.pair (unary.list.pair unary.list.list))

theorem row_ok (n w v : ℕ) : row.Accepts (rowCodec n w v) :=
  (perm n).pair ((perm v).pair ((perm w).pair nat.list.list))

end Cursor

structure Data {α : Type} (Γ : Context α) (X : α → Query) : Prop where
  measure : Num Γ (fun a => (X a).measure)
  header : Word Γ (fun a => Codec.nat.list.put (X a).header)
  points : Word Γ (fun a => Codec.nat.list.put (X a).points)
  basis : Word Γ (fun a => Codec.nat.list.list.put (X a).basis)
  rows : Word Γ (fun a => (rowCodec (X a).n (X a).w (X a).v).list.put (X a).rows)
  roots : Word Γ (fun a => (Codec.permutation (X a).n).list.put (X a).roots)
  source : Word Γ (fun a => Codec.nat.list.put (X a).source)
  target : Word Γ (fun a => Codec.nat.list.put (X a).target)

namespace Data

variable {α : Type} {Γ : Context α} {X : α → Query} {tail : α → Bits}

theorem word (h : Data Γ X) : Word Γ (fun a => (X a).word) :=
  (((((h.measure.put.append h.header).append h.points).append h.basis).append h.rows).append
    h.roots).append (h.source.append h.target)

theorem read (hw : Word Γ (fun a => (X a).word ++ tail a)) : Data Γ X ∧ Word Γ tail := by
  simp only [Query.word,vectorWord,vectorBase,List.append_assoc] at hw
  have hm : Num Γ (fun a => (X a).measure) := hw.headField.congr (fun _ => field_zero _ _)
  obtain ⟨_,h₁⟩ := Cursor.cut (x := fun a => (X a).measure) (fun _ => Cursor.nat) hw
  obtain ⟨hd,h₂⟩ := Cursor.cut (x := fun a => (X a).header) (fun _ => Cursor.nat.list) h₁
  obtain ⟨hp,h₃⟩ := Cursor.cut (x := fun a => (X a).points) (fun _ => Cursor.nat.list) h₂
  obtain ⟨hb,h₄⟩ := Cursor.cut (x := fun a => (X a).basis) (fun _ => Cursor.nat.list.list) h₃
  obtain ⟨hg,h₅⟩ := Cursor.cut (x := fun a => (X a).rows)
    (fun a => (Cursor.row_ok (X a).n (X a).w (X a).v).list) h₄
  obtain ⟨hr,h₆⟩ := Cursor.cut (x := fun a => (X a).roots)
    (fun a => (Cursor.perm (X a).n).list) h₅
  change Word Γ (fun a => (Codec.nat.list.put (X a).source ++ Codec.nat.list.put (X a).target)
    ++ tail a) at h₆
  simp only [List.append_assoc] at h₆
  obtain ⟨hx,h₇⟩ := Cursor.cut (x := fun a => (X a).source) (fun _ => Cursor.nat.list) h₆
  obtain ⟨hy,ht⟩ := Cursor.cut (x := fun a => (X a).target) (fun _ => Cursor.nat.list) h₇
  exact ⟨⟨hm,hd,hp,hb,hg,hr,hx,hy⟩,ht⟩

theorem of_word (hw : Word Γ (fun a => (X a).word)) : Data Γ X :=
  (read (X := X) (hw.append (Word.const Γ []))).1

end Data
end GI.Quartic.Large.Linear.Jobs.Transport
