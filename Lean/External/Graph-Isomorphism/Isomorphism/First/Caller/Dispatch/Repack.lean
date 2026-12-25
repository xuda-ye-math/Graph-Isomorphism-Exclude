module

public import Isomorphism.First.Caller.Dispatch.Interface

@[expose] public section

/-!
# Recompressing the successful primitive-service return

The formula reads the ambient permutation degree from the saved
original packet. Its output is exactly the numbered form of the
extra shrink operation in the long-block dialogue.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.RAM.Formula GI.Tables

structure Repack (deg : ℕ) where
  program : Program
  A : ℕ
  b : ℕ
  run : ∀ {d : ℕ} (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (z : Tables.Answer w.baseGroup), Compact w.p z →
    ∀ s, ready deg w h hf s → s.reg 0 = Orbits.wire w h hf z →
    ∀ N, (Orbits.bits w h hf).length+2 ≤ N →
      RunsTo program s (s.set 0 (Orbits.wire w h hf (shrink (w.firstBase h hf) z)))
        (A*N^b)

namespace Repack

structure Data where
  t : Tables.Packet
  z : Tables.Answer (Faithful.Perm t.degree)

def old (x : Data) := (Faithful.Payload.cosetCodec x.t.degree).option.put x.z

def ports : Context Data := ⟨Bool, fun b x => if b then x.t.encode else old x⟩

theorem output_word : Word ports (fun x => First.Restrict.compactBits x.z) :=
  First.Restrict.compact_word
    (First.Restrict.degree_num (t := Data.t) (Word.input ports true)) (Word.input ports false)

def build (deg : ℕ) : Repack deg := Classical.choice (by
  let loc := fun i : Bool => if i then 30+deg else 0
  have hl : ∀ i, loc i < 30+(deg+12) := by
    rintro (_ | _) <;> simp only [loc,Bool.false_eq_true,ite_false,ite_true] <;> omega
  obtain ⟨p,b,⟨A,e,price⟩,run⟩ := output_word.assign loc hl
    (show 0 < 30+(deg+12) by omega)
  refine ⟨p,A,8*e,?_⟩
  intro d w h hf z hz s hr hw N hN
  let R := w.firstBase h hf
  let x : Data := ⟨(w.firstTable h hf).packet R,z.map (GeneratorCoset.project R.action)⟩
  have he := Orbits.wire_size hN z hz
  have ht : (Orbits.bits w h hf).length ≤ N^7 :=
    (show (Orbits.bits w h hf).length ≤ N by omega).trans (Nat.le_self_pow (by decide) _)
  have out := run s x (N^7) (by rintro (_ | _); exact hw; exact hr.2)
    (by rintro (_ | _); exact he; exact ht)
    (by rw [hw]; exact he) (fun j hj => hr.1.1 j (.inr hj))
  have eq : First.Restrict.compactBits x.z = Orbits.wire w h hf (shrink R z) :=
    congrArg (Faithful.Payload.cosetCodec w.p).option.put (First.Restrict.compact_project R z)
  rw [eq] at out
  refine out.mono ((price _).trans ?_)
  rw [Nat.pow_mul]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Size.add (by omega) le_rfl (Nat.one_le_pow _ _ (by omega)))

end Repack
end GI.Graph.FirstPlans.Frame.Layers
