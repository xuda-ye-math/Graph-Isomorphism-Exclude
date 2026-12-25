module

public import GIMachine.First.Wreath.Ask
public import GIMachine.First.Meet.Finish

@[expose] public section

/-!
# Local storage bounds for the wreath routine

The common bound n dominates both degrees, the two uncompressed
generator counts retained in the source, and the enlarged degree.
The matrix needs only compactness in the original degree.
-/

namespace GI.RAM.First.Blocks

open GI.Faithful GI.Tables Formula

def sequence (n k : ℕ) := n + 1 + n*k
def permutation (n : ℕ) := sequence n (n+1)
def allowance (n : ℕ) :=
  let p := permutation n
  (n+1 + (n+1)) + p + p + sequence n p + sequence n (p+p) +
    sequence n (sequence n ((n+2)^5)) + (n+2)^5

theorem sequence_mono {a b m n : ℕ} (h : m ≤ n) (g : a ≤ b) :
    sequence m a ≤ sequence n b :=
  Nat.add_le_add (Nat.add_le_add_right h 1) (Nat.mul_le_mul h g)

theorem sequence_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun n => sequence n (f n)) :=
  (Poly.input.add (Poly.const 1)).add (Poly.input.mul h)

theorem allowance_poly : Poly allowance := by
  have a := Poly.input.add (Poly.const 1)
  have p := sequence_poly a
  have b := Meet.power (Poly.input.add (Poly.const 2)) 5
  exact (((((((a.add a).add p).add p).add (sequence_poly p)).add (sequence_poly (p.add p))).add
    (sequence_poly (sequence_poly b))).add b)

variable {G : Type} [Group G] {s q d n : ℕ}

theorem permutation_length (g : Perm s) (hs : s ≤ n) :
    ((Codec.permutation s).put g).length ≤ permutation n :=
  (Codec.permutation_length_le g).trans (sequence_mono hs (Nat.add_le_add_right hs 1))

theorem header_length (hs : s ≤ n) (hq : q ≤ n) : (header s q).length ≤ allowance n := by
  rw [header,List.length_append,Codec.nat_length,Codec.nat_length]
  dsimp only [allowance]
  omega

structure Fits (v : Data s q) (n : ℕ) : Prop where
  degree : s ≤ n
  arity : q ≤ n
  enlarged : q+q*s ≤ n
  ambient : v.ambient.length ≤ n
  stabilizers : v.stabilizers.length ≤ n
  cells : ∀ i j, Compact s (v.cells i j)

theorem Fits.encode {v : Data s q} (h : Fits v n) : v.encode.length ≤ allowance n := by
  have h₁ := permutation_length v.shift h.degree
  have h₂ := permutation_length v.matching h.arity
  have h₃ := ((Codec.permutation s).list_length_le v.ambient (permutation n)
    (fun g _ => permutation_length g h.degree)).trans (sequence_mono h.ambient le_rfl)
  have h₄ := ((Packet.columnCodec s q).list_length_le v.stabilizers
    (permutation n + permutation n) (by
      intro g _
      change ((Codec.permutation s).put g.1 ++ (Codec.permutation q).put g.2).length ≤ _
      rw [List.length_append]
      exact Nat.add_le_add (permutation_length _ h.degree) (permutation_length _ h.arity))).trans
        (sequence_mono h.stabilizers le_rfl)
  let c := (Payload.cosetCodec s).option
  have row (i : Fin q) :
      ((c.vector q).put (v.cells i)).length ≤ sequence n ((n+2)^5) :=
    (c.vector_length_le _ _ (fun j => (Meet.tag_length _ (h.cells i j)).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right h.degree 2) 5))).trans
        (sequence_mono h.arity le_rfl)
  have h₅ : ((Packet.matrixCodec s q).put v.cells).length ≤
      sequence n (sequence n ((n+2)^5)) :=
    ((c.vector q).vector_length_le v.cells _ row).trans (sequence_mono h.arity le_rfl)
  simp only [Data.encode,List.length_append,Codec.nat_length,allowance]
  have := h.degree
  have := h.arity
  omega

theorem reply_length (R : Numbered d s G) (he : q+q*s ≤ n)
    {z : Option (GeneratorCoset (Source d q G))} (hz : Compact (q+q*s) z) :
    (Meet.tag (z.map (GeneratorCoset.project (action R q)))).length ≤ allowance n := by
  have e := Meet.tag_length _ (Meet.projected_compact (action R q) z hz)
  exact e.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right he 2) _).trans (Nat.le_add_left _ _))

theorem visible_length (R : Numbered d s G) (hq : 1 ≤ q) (he : q+q*s ≤ n)
    {z : Option (GeneratorCoset (Source d q G))} (hz : Compact (q+q*s) z) :
    ∀ y, z.map (visible R hq) = some y → y.generators.length ≤ (n+1)^2 := by
  intro y h
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [visible,read,Shared.project,GeneratorCoset.project,List.length_map]
  exact (hz u hu).trans (Nat.pow_le_pow_left (by omega) 2)

end GI.RAM.First.Blocks
