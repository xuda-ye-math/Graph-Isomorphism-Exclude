module

public import Isomorphism.Quartic.Affine.Advance.Given
public import GIMachine.Enumeration.Affine.Advance.Arithmetic
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.Enumeration.Affine.Induced.Padding

@[expose] public section

/-!
# Reading the perfect-layer branch
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

namespace PerfectCase

variable {k a : ℕ}

variable {α β : Type} {Γ : Context α} {Δ : Context β}

namespace Given

variable {e : α → PerfectCase k}

theorem enumerationRead (a : ℕ) (hx : Word Γ (fun i => (e i).argument))
    (hd : Num Γ (fun i => (e i).d))
    (hw : Num Γ (fun i => GI.Enumeration.workScale (e i).d)) : Given Γ a e := by
  unfold PerfectCase.argument at hx
  obtain ⟨hk,hx⟩ := Fields.split hx
  obtain ⟨hl,hi⟩ := Fields.split hx
  unfold Descent.Problem.input at hi
  obtain ⟨hn,ht⟩ := Labels.readNat hi
  have h := Data.read ht
  have hc := Induced.visible_capacity_enumeration k hw hn
  have hl' : Word Γ (fun i => Driver.frame (Principal.gens (e i).u (e i).L.w.lower) ++
      (Driver.frame (Principal.gens (e i).u (e i).L.w.upper) ++
        (Codec.permutation (e i).m).put ((e i).u (e i).L.w.seed))) :=
    (hl.drop (Num.const _ 2)).congr fun _ => rfl
  obtain ⟨lo,r⟩ := Fields.split hl'
  obtain ⟨up,seed⟩ := Fields.split r
  exact ⟨h,hd,(hd.add (Num.const _ 2)).add (Cap.log_num hn),
    Grade.enumerationExceptional (fun i => (e i).toLeaf) a hc hd,hk,
    ⟨fun i => ⟨(e i).adjointView⟩,h.degree,h.perms,lo,up,seed⟩⟩

end Given
end PerfectCase
end GI.RAM.First.Quartic.Inflation.Affine.Principal
