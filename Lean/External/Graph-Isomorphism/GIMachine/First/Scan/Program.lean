module

public import GIMachine.First.Scan.Iterate
public import GIMachine.First.Restrict.Single

@[expose] public section

/-!
# A uniform machine for the capped image list

The program reads the cap and the numbered columns only. No oracle or
group operation on the ambient group is available to it. The cap is
charged in unary and can be zero.
-/

namespace GI.RAM.First.Scan

open Formula Tables
open GI.Faithful (Perm)

structure PacketData where
  s : ℕ
  q : ℕ
  cap : ℕ
  gs : Columns s q

namespace PacketData

def encode (z : PacketData) :=
  Codec.nat.put z.cap ++ (Codec.nat.put z.s ++ (Codec.nat.put z.q ++
    (Packet.columnCodec z.s z.q).list.put z.gs))

def result (z : PacketData) :=
  (Packet.columnCodec z.s z.q).list.option.put (state z.gs z.cap z.cap)

theorem word : Word (Restrict.single encode) result := by
  have h := Restrict.input encode
  have hs : Num (Restrict.single encode) PacketData.s :=
    (h.field (Num.const _ 1)).congr (fun _ => by rw [encode, field_succ, field_zero])
  have hq : Num (Restrict.single encode) PacketData.q :=
    (h.field (Num.const _ 2)).congr (fun _ => by rw [encode, field_succ, field_succ, field_zero])
  have hc : Num (Restrict.single encode) PacketData.cap :=
    h.headField.congr (fun _ => field_zero _ _)
  have hg : Batch (Restrict.single encode) PacketData.gs :=
    (h.afterFields (Num.const _ 3)).congr
      (fun _ => by rw [encode, Restrict.after_succ, Restrict.after_succ, Restrict.after_one])
  exact optional_result hs hq hc hg

theorem length (z : PacketData) :
    z.encode.length+1 ≤ (16+z.cap+z.s+z.q+z.gs.length)^5 := by
  let n := 16+z.cap+z.s+z.q+z.gs.length
  have h : 2 ≤ n := by unfold n; omega
  have hq : z.q+1 ≤ n := by unfold n; omega
  have hs : z.s+1 ≤ n := by unfold n; omega
  have hg : z.gs.length ≤ n := by unfold n; omega
  have hw : width z.s z.q ≤ n^3 :=
    Size.add h (Nat.pow_le_pow_left hs 2) (Nat.pow_le_pow_left hq 2)
  have main : z.gs.length*width z.s z.q ≤ n^4 := Size.mul (Size.one hg) hw
  have base : n ≤ n^4 := Nat.le_self_pow (by decide : 4 ≠ 0) _
  apply le_trans _ (Size.add h base main)
  rw [encode, List.length_append, List.length_append, List.length_append,
    Codec.nat_length, Codec.nat_length, Codec.nat_length]
  have := batch_bound z.gs
  unfold n
  omega

end PacketData

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ k {G : Type} [Group G] {s q : ℕ}
      (ρ : RightAction G (Fin q)) (v : G →* Perm s) (gs : List G) (cap : ℕ) (u : State),
      high k u →
      RunsTo (P k) (u.set 0 (input ρ v gs cap)) (u.set 0 (output ρ v gs cap))
        (A * (16+cap+s+q+gs.length)^b) := by
  obtain ⟨P,A,b,run⟩ := Restrict.single_program PacketData.word
  refine ⟨P,A,5*b,?_⟩
  intro k G inst s q ρ v gs cap u hh
  let z : PacketData := ⟨s,q,cap,gs.map (v.prod ρ.toPerm)⟩
  have he : z.result = output ρ v gs cap :=
    congrArg (Packet.columnCodec s q).list.option.put (state_eq ρ v gs cap)
  have h := run k z u hh
  rw [he] at h
  have hg : z.gs.length = gs.length := List.length_map _
  have hlen := z.length
  rw [hg] at hlen
  rw [Nat.pow_mul]
  exact h.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen _))

theorem exists_routine : Nonempty Routine := by
  obtain ⟨P,A,b,run⟩ := program
  exact ⟨P,fun _ => A,b,fun k _ _ _ _ ρ v gs cap u _ => run k ρ v gs cap u⟩

noncomputable def routine : Routine := Classical.choice exists_routine

end GI.RAM.First.Scan
