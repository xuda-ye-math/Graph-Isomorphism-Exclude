module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Frame
public import GIMachine.Quartic.Aligned.Common.Fields
public import GIReduce.Algebra.Finite.Cost.Width

@[expose] public section

/-!
# A single packet for each numbered affine job

The header records the prime, degree and number of tests. Four frames
contain the permutations, spanning rows, displacement rows and action
matrices. The target is the remaining row.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula GI.RAM.Quartic.Aligned.Common

def Job.packet (X : Job) :=
  let perms := (Codec.permutation X.n).list.put (X.N.gens.map X.act)
  let basis := X.rows X.N.coords.gens
  let offsets := X.rows (X.N.gens.map X.x.f)
  Codec.nat.put X.p ++ (Codec.nat.put X.n ++ (Codec.nat.put X.N.coords.tests.length ++
    (Driver.frame perms ++ (Driver.frame basis ++ (Driver.frame offsets ++
      (Driver.frame X.matrices ++ X.row X.x.target))))))

namespace Input

variable {α : Type} {Γ : Context α} {X : α → Job}

theorem packet (h : Input Γ X) : Word Γ (fun a => (X a).packet) :=
  h.toData.prime.put.append (h.toData.degree.put.append (h.toData.width.put.append
    ((Fields.frame_word h.toData.gens).append ((Fields.frame_word h.toData.basis).append
      ((Fields.frame_word h.offsets).append ((Fields.frame_word h.toData.actions).append h.goal))))))

private theorem header {u : α → ℕ} {w : α → Bits}
    (h : Word Γ (fun a => Codec.nat.put (u a) ++ w a)) : Num Γ u ∧ Word Γ w :=
  ⟨h.headField.congr fun _ => field_zero _ _,
    (h.afterFields (Num.const Γ 1)).congr fun _ => Restrict.after_one _ _⟩

theorem read (h : Word Γ (fun a => (X a).packet)) : Input Γ X := by
  unfold Job.packet at h
  dsimp only at h
  obtain ⟨prime,h⟩ := header h
  obtain ⟨degree,h⟩ := header h
  obtain ⟨width,h⟩ := header h
  obtain ⟨gens,h⟩ := Fields.split h
  obtain ⟨basis,h⟩ := Fields.split h
  obtain ⟨offsets,h⟩ := Fields.split h
  obtain ⟨actions,goal⟩ := Fields.split h
  exact ⟨⟨prime,degree,width,gens,basis,actions⟩,offsets,goal⟩

end Input
end GI.RAM.First.Quartic.Inflation.Solvable
