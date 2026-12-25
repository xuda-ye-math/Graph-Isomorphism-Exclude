module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Input
public import GIMachine.Quartic.Solvable.Cut.Encoding

@[expose] public section

/-!
# Physical representation of two row spaces

The subspace stack uses the ordered action of the affine solver and
two (possibly empty) lists of generating rows. No echelon basis is
assumed at this point. Both row lists stay in the original order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM

open Formula Image GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.FiniteAlgebra.Transport

def Job.packet (X : Job) :=
  let perms := (Codec.permutation X.n).list.put (X.N.gens.map X.act)
  let basis := X.rows X.N.coords.gens
  Codec.nat.put X.p ++ (Codec.nat.put X.n ++ (Codec.nat.put X.N.coords.tests.length ++
    (Driver.frame perms ++ (Driver.frame basis ++ (Driver.frame X.matrices ++
      (Driver.frame (X.rows X.request.rs) ++ X.rows X.request.ts))))))

namespace Input

variable {α : Type} {Γ : Formula.Context α} {X : α → Job}

theorem packet (h : Input Γ X) : Word Γ (fun a => (X a).packet) :=
  h.toData.prime.put.append (h.toData.degree.put.append (h.toData.width.put.append
    ((Fields.frame_word h.toData.gens).append ((Fields.frame_word h.toData.basis).append
      ((Fields.frame_word h.toData.actions).append ((Fields.frame_word h.source).append h.target))))))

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
  obtain ⟨actions,h⟩ := Fields.split h
  obtain ⟨source,target⟩ := Fields.split h
  exact ⟨⟨prime,degree,width,gens,basis,actions⟩,source,target⟩

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM
