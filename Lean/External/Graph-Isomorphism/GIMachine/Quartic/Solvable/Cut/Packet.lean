module

public import GIMachine.Quartic.Solvable.Cut.Encoding
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Rows

@[expose] public section

/-!
# A uniform bit bound on each numbered job

The width dominates the number of spanning rows and the number of
coordinate tests. The action matrices can therefore be counted using
the same bound on each of their two row dimensions.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable

open GI.Tables

theorem Frame.matrices_size (F : Frame) {n : ℕ} (hn : 2 ≤ n) (hp : F.p ≤ n)
    (hw : F.N.width ≤ n) (hg : F.N.gens.length ≤ n) :
    F.matrices.length ≤ n^7 := by
  apply Size.list Codec.nat.list.list _ hn (Size.one (by rw [List.length_map]; exact hg))
    (by decide : 1 ≤ 5)
  intro y hy
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hy
  exact Affine.rows_bound F.N.coords hn hp (le_trans (le_max_right _ _) hw) (F.images g)
    (by rw [images,List.length_map]; exact le_trans (le_max_left _ _) hw)

theorem Job.size (X : Job) {n : ℕ} (hn : 2 ≤ n) (hp : X.p+1 ≤ n) (hm : X.n+1 ≤ n)
    (hw : X.N.width+1 ≤ n) (hg : X.N.gens.length ≤ n) : X.packet.length ≤ n^16 := by
  have hc : X.p ≤ n := by omega
  have hr : X.N.coords.gens.length ≤ n := (le_max_left _ _).trans ((Nat.le_succ _).trans hw)
  have ht : X.N.coords.tests.length+1 ≤ n :=
    (Nat.succ_le_succ (le_max_right _ _)).trans hw
  have hl : X.N.coords.tests.length ≤ n := by omega
  have perm := Size.list (Codec.permutation X.n) (X.N.gens.map X.act) hn
    (Size.one (by rw [List.length_map]; exact hg)) (by decide : 1 ≤ 2)
    (fun g _ => Size.permutation hm g)
  have basis := Affine.rows_bound X.N.coords hn hc hl _ hr
  have offsets := Affine.rows_bound X.N.coords hn hc hl (X.N.gens.map X.x.f)
    (by rw [List.length_map]; exact hg)
  have acts := X.toFrame.matrices_size hn hc ((Nat.le_succ _).trans hw) hg
  have goal := Affine.row_bound X.N.coords hn hc hl X.x.target
  simp only [packet,List.length_append,Codec.nat_length]
  exact Size.plus hn (Size.one hp) (Size.plus hn (Size.one hm) (Size.plus hn (Size.one ht)
    (Size.plus hn (Affine.frame_bound hn perm) (Size.plus hn (Affine.frame_bound hn basis)
      (Size.plus hn (Affine.frame_bound hn offsets)
        (Size.plus hn (Affine.frame_bound hn acts) goal))))))

end GI.RAM.First.Quartic.Inflation.Solvable
