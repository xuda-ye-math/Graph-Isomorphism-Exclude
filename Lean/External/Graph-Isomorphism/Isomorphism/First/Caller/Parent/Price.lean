module

public import Isomorphism.First.Caller.Parent.Select

@[expose] public section

/-!
# Price of one complete layer preparation

The legend has one label per row and has quadratic length in the size
of the original packet. The cost bound for the upper columns therefore
contributes twice its exponent. All the auxiliary programs are paid
once for the entire layer.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables GI.Faithful GI.RAM.First.Parent

variable {G : Type} [Group G] {d n m s : ℕ} {ρ : RightAction G (Fin n)}
    {σ : RightAction G (Fin m)} (R : Numbered d s G) (c : Cells G n)

theorem packet_size (ρ : RightAction G (Fin n)) :
    n + R.gens.length ≤ (packet R ρ c).encode.length := by
  simp only [packet,Tables.Packet.encode,Tables.Packet.codec,Codec.pair,Codec.list,columns,
    List.length_append,List.length_map,Codec.nat_length]
  omega

theorem legend_size (p : Layer ρ σ) : (legend p).length ≤ (n+2)^2 := by
  have h := Codec.vector_length_le Codec.nat (fun i => (p.parent i).val) m
    (fun i => by rw [Codec.nat_length]; exact (p.parent i).isLt)
  have e := p.parent_count
  have e' := Nat.mul_le_mul_left n e
  rw [legend,List.length_append,Codec.nat_length]
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add]
  omega

namespace Choice

variable (L : Choice) (P : Projection) (H : Parent)

def totalA (k : ℕ) := P.A + L.A (30+k+30)*16^L.b + 40 + H.A k * 2^H.b

def totalB := max (max P.b L.b) (max 2 (2*H.b))

theorem price (k a g b : ℕ) (hn : n+g ≤ a) (hb : b ≤ (n+2)^2) :
    1 + L.cost P k n g a b + H.A k * (b+a+2)^H.b ≤
      L.totalA P H k * (a+2)^(L.totalB P H) := by
  let N := a+2
  let t := L.totalB P H
  have hN : 0 < N := by unfold N; omega
  have mono (i j : ℕ) (h : i ≤ j) := Nat.pow_le_pow_right hN h
  have u : 1 ≤ N^t := Nat.one_le_pow _ _ hN
  have v : N ≤ N^t := Nat.le_self_pow (by unfold t totalB; omega) N
  have x : (a+1)^P.b ≤ N^t := (Nat.pow_le_pow_left (by unfold N; omega : a+1 ≤ N) _).trans
    (mono _ _ (by unfold t totalB; omega))
  have y : (16+n+g)^L.b ≤ 16^L.b * N^t := by
    refine (Nat.pow_le_pow_left (by unfold N; omega : 16+n+g ≤ 16*N) _).trans ?_
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (mono _ _ (by unfold t totalB; omega))
  have hb' : b ≤ N^2 := hb.trans (Nat.pow_le_pow_left (by unfold N; omega) _)
  have w : b ≤ N^t := hb'.trans (mono _ _ (by unfold t totalB; omega))
  have z : (b+a+2)^H.b ≤ 2^H.b * N^t := by
    have h2 := Nat.le_self_pow (by decide : 2 ≠ 0) N
    refine (Nat.pow_le_pow_left (by unfold N at *; omega : b+a+2 ≤ 2*N^2) _).trans ?_
    rw [Nat.mul_pow,← Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (mono _ _ (by unfold t totalB; omega))
  have hx := Nat.mul_le_mul_left P.A x
  have hy := Nat.mul_le_mul_left (L.A (30+k+30)) y
  have hz := Nat.mul_le_mul_left (H.A k) z
  rw [← Nat.mul_assoc] at hy hz
  rw [cost,totalA,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  unfold t N at *
  omega

end Choice

end GI.Graph.FirstPlans.Frame.Layers
