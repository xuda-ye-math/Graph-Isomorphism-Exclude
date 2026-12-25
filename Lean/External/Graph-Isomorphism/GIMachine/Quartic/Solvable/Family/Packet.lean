module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Decision
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Rows
public import GIReduce.Algebra.Finite.Cost.Width

@[expose] public section

/-!
# Ordered spanning families for narrowing

Each block is a counted matrix with the same column tests as the
current frame. The numbers of rows may vary. A change of group alone
preserves the whole packet, including zero and repeated blocks.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Family

open Formula GI.Tables

def packet (F : Frame) {k : ℕ} (B : F.N.Family k) :=
  Codec.nat.list.list.list.put (List.ofFn fun i => (B.block i).map F.values)

variable (F : Frame) {k : ℕ} (B : F.N.Family k)

theorem packet_eq :
    packet F B = Codec.nat.put B.size ++ (List.ofFn fun i => F.rows (B.block i)).flatten := by
  let f := fun i => (B.block i).map F.values
  change Codec.nat.put (List.ofFn f).length ++ (List.ofFn f).flatMap Codec.nat.list.list.put = _
  rw [List.length_ofFn, List.flatMap_def, List.map_ofFn]
  rfl

theorem restricted (s : List F.N.G) :
    packet (F.restrict s) (B.restrict s) = packet F B := rfl

theorem blocks (s : List F.N.G) (A : (F.N.restrict s).Family k) :
    packet (F.restrict s) A = F.blocks A := rfl

theorem size (F : Frame) {k : ℕ} (B : F.N.Family k) {n : ℕ} (hn : 2 ≤ n)
    (hp : F.p ≤ n) (hw : F.N.width ≤ n) (hs : B.size ≤ n^2)
    (hr : ∀ i, (B.block i).length ≤ n) : (packet F B).length ≤ n^10 := by
  let l := List.ofFn fun i => (B.block i).map F.values
  have hl : l.length ≤ n^2 := by simpa only [l, List.length_ofFn] using hs
  refine Size.up hn (Size.list Codec.nat.list.list l hn hl (by decide : 1 ≤ 5) ?_) (by decide)
  intro z hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  exact Affine.rows_bound F.N.coords hn hp ((le_max_right _ _).trans hw) _ (hr i)

variable {α : Type} {Γ : Context α} {T : α → Frame} {m : α → ℕ}
    (A : ∀ a, (T a).N.Family (m a))

theorem count (h : Word Γ (fun a => packet (T a) (A a))) :
    Num Γ (fun a => (A a).size) := by
  apply h.headField.congr
  intro a
  rw [packet_eq, field_zero]

theorem build (hs : Num Γ (fun a => (A a).size))
    (h : Word (Γ.bindFin (fun a => (A a).size))
      (fun z => (T z.1).rows ((A z.1).block z.2))) :
    Word Γ (fun a => packet (T a) (A a)) := by
  apply (hs.put.append (Word.tabulateFin hs (f := fun a i => (T a).rows ((A a).block i)) h)).congr
  exact fun a => (packet_eq (T a) (A a)).symm

end GI.RAM.First.Quartic.Inflation.Solvable.Family
