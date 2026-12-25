module

public import Isomorphism.First.Quartic.Ordinary.RowSource.Root
public import Isomorphism.First.Quartic.Ordinary.Residual.Prepare

@[expose] public section

/-!
# Installing the top field at the physical ordinary entry

The input tape is retained. The insertion program restores all
registers other than zero and starts its scratch area above the
saved tape. Its bound is polynomial in the original packet length.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary
open GI.RAM.Quartic.Aligned.Common

namespace Installation

structure Root where
  d : ℕ
  hd : 5 ≤ d
  j : Internal d
  F : Frame j
  entry : Large.Entry F

theorem insert : Labels.Transform (fun x : Root => initial x.F)
    (fun x => initialVisible x.F) := by
  intro α Γ x h
  have hw : Word Γ (fun i => Codec.nat.put (x i).j.measure ++ packet (x i).F) :=
    (h.drop (Num.const Γ 1)).congr (fun _ => rfl)
  obtain ⟨hm,hp⟩ := Labels.readNat hw
  have ht := TopData.ofEntry (F := fun i => (x i).F)
    (fun i => (x i).hd) (fun i => (x i).entry) hp
  exact (Word.bit Γ false).append (hm.put.append ((Fields.frame_word ht.write).append hp))

theorem bound {d : ℕ} {j : Internal d} (F : Frame j) :
    (initial F).length + 1 ≤ 20 * ((packet F).length + 1) := by
  have hp : j.payload.encode.length ≤ (packet F).length := by
    rw [packet,FrameTable.Promotion.wrap_length]
    omega
  have hm : j.measure = 16 + j.payload.encode.length := rfl
  rw [initial,List.length_cons,List.length_append,Codec.nat_length]
  omega

theorem exists_prepare (m : ℕ) : Nonempty (Prepare m) := by
  obtain ⟨P,A,b,run⟩ := insert.program
  refine ⟨⟨P (3+m),A*20^b,b,?_⟩⟩
  intro d hd j F _ he _ s hs
  have hh : First.high (3+m) s := fun i hi => hs.2 i (by omega)
  apply (run (3+m) ⟨d,hd,j,F,he⟩ s hh).mono
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left A (Nat.pow_le_pow_left (bound F) b)

end Installation

def prepare (m : ℕ) : Prepare m := Classical.choice (Installation.exists_prepare m)

end GI.Quartic.OrdinaryRAM.Regular.Layers
