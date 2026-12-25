module

public import GIMachine.Quartic.Aligned.Joined.Wire
public import GIMachine.Driver.Stack
public import GIReduce.Bound.Intersection.Encoding

@[expose] public section

/-!
# Serialization of the loop state

Keep the unchanged source word and a compressed generator coset in
the faithful product action. At a fixed point, append the two cosets
in the smaller common action. Their bounds hold for arbitrary replies.
-/

namespace GI.RAM.QuarticJoined

open GI.Faithful GI.Faithful.Linked GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q}

def present {H : Type} [Group H] {t : ℕ} (M : Numbered d t H) (z : GeneratorCoset H) :=
  (Payload.cosetCodec t).put (z.project M.action)

def cosetBound (t : ℕ) := Payload.listBound t + Payload.permBound t

theorem present_bound {H : Type} [Group H] {t : ℕ} (M : Numbered d t H) (z : GeneratorCoset H)
    (hz : z.generators.length ≤ t^2) : (present M z).length ≤ cosetBound t := by
  exact Payload.coset_length _ (by simpa only [GeneratorCoset.project,List.length_map] using hz)

theorem coset_bound (t : ℕ) : cosetBound t ≤ (t+2)^5 := by
  unfold cosetBound
  have := Payload.polynomial t
  omega

variable (root : Bits) (A B : x.Side) (u : Perm n)

def packet (z : A.Packet B u) := Driver.frame root ++ present (A.covers B) z.value

def data : Wire A B u where
  packet := packet root A B u
  ready l := Driver.frame (packet root A B u l.packet) ++
    (Driver.frame (present l.packet.C.host l.first) ++ present l.packet.C.host l.second)

def packetBound (b s n : ℕ) := 2*b + 1 + cosetBound ((s+n)+(s+n))

def readyBound (b s n : ℕ) := 2*packetBound b s n + 2 + 3*cosetBound (s+n)

theorem packet_length (z : A.Packet B u) :
    (packet root A B u z).length ≤ packetBound root.length s n := by
  rw [packet,List.length_append,Driver.frame_length]
  exact Nat.add_le_add_left (present_bound _ _ z.short) _

theorem data_bound : (data root A B u).Bound (readyBound root.length s n) := by
  constructor
  · intro z
    apply (packet_length root A B u z).trans
    unfold readyBound
    omega
  intro l
  simp only [data, List.length_append,Driver.frame_length,readyBound]
  have ht := packet_length root A B u l.packet
  have h₁ := present_bound l.packet.C.host l.first l.first_length
  have h₂ := present_bound l.packet.C.host l.second l.second_length
  omega

theorem ready_bound (b s n : ℕ) : readyBound b s n ≤ 71*(b+s+n+2)^5 := by
  let w := b+s+n+2
  have h₁ : cosetBound (s+n) ≤ w^5 :=
    (coset_bound _).trans (Nat.pow_le_pow_left (by unfold w; omega) _)
  have h₂ : cosetBound ((s+n)+(s+n)) ≤ 32*w^5 := by
    have h := (coset_bound ((s+n)+(s+n))).trans
      (Nat.pow_le_pow_left (show s+n+(s+n)+2 ≤ 2*w by unfold w; omega) 5)
    rw [Nat.mul_pow] at h
    exact h
  have hw := Nat.le_self_pow (by decide : 5 ≠ 0) w
  change _ ≤ 71*w^5
  have : b+1 ≤ w := by unfold w; omega
  unfold readyBound packetBound
  omega

theorem ranks_bound [Finite Q] [DecidableEq Q]
    (z : A.Packet B u) (l r : Answer (A.Product B)) :
    ((data root A B u).ranks z l r).length ≤ 373*(root.length+s+n+2)^5 := by
  apply ((data root A B u).ranks_length (data_bound root A B u) z l r).trans
  let w := root.length+s+n+2
  have hh : (s+n+(s+n))^2 ≤ 4*w^5 := by
    have h := (Nat.pow_le_pow_left (show s+n+(s+n) ≤ 2*w by unfold w; omega) 2).trans
      (show (2*w)^2 ≤ 4*w^5 by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold w; omega) (by decide)))
    exact h
  have hw : 1 ≤ w^5 := Nat.one_le_pow _ _ (by unfold w; omega)
  have hr : readyBound root.length s n ≤ 71*w^5 := ready_bound _ _ _
  change _ ≤ 373*w^5
  unfold Wire.lengthBudget
  omega

end GI.RAM.QuarticJoined
