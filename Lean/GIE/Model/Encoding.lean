module

public import GIModel.Lengths

@[expose] public section

/-! # Two independent graph orders and arbitrary adjacency list orders -/

namespace GIE

open GI

/-- A length header followed by a payload indexed by the value of that header. -/
def indexed {A : ℕ → Type} (c : ∀ n, Codec (A n)) : Codec (Σ n, A n) where
  put x := Codec.nat.put x.1 ++ (c x.1).put x.2
  read w := do
    let (n, w') ← Codec.nat.read w
    let (x, tail) ← (c n).read w'
    return (⟨n,x⟩, tail)
  spec := by
    rintro w ⟨n,x⟩ tail
    constructor
    · intro hw
      cases h : Codec.nat.read w with
      | none => simp [h] at hw
      | some z =>
        obtain ⟨m, v⟩ := z
        rw [h] at hw
        change ((c m).read v).bind (fun z => some ((⟨m,z.1⟩ : Σ n, A n),z.2)) = _ at hw
        obtain ⟨⟨y,u⟩,hy,hxy⟩ := Option.bind_eq_some_iff.mp hw
        replace hxy := Option.some.inj hxy
        change ((⟨m,y⟩ : Σ n, A n),u) = (⟨n,x⟩,tail) at hxy
        obtain ⟨e,rfl⟩ := Prod.mk.inj hxy
        cases e
        rw [(Codec.nat.spec _ _ _).mp h, ((c _).spec _ _ _).mp hy, List.append_assoc]
    · rintro rfl
      simp

abbrev TableInput := Σ n, Rows n
def graphCode : Codec TableInput := indexed Codec.rows
def pairCode := graphCode.pair graphCode

variable {r s n : ℕ} {G : SimpleGraph (Fin r)} {H : SimpleGraph (Fin s)} {w : Bits}

def encodePair (a : Rows r) (b : Rows s) : Bits :=
  pairCode.put (⟨r,a⟩,⟨s,b⟩)

/-- No threshold, size bound or structural promise is part of the word. -/
def PairEncoding (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s)) (w : Bits) : Prop :=
  ∃ (a : Rows r) (b : Rows s), Presents a G ∧ Presents b H ∧ w = encodePair a b

theorem exists_encoding (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s)) :
    ∃ w, PairEncoding G H w := by
  obtain ⟨a, ha⟩ := exists_presentation G
  obtain ⟨b, hb⟩ := exists_presentation H
  exact ⟨_,a,b,ha,hb,rfl⟩

theorem reordered {a a' : Rows r} {b b' : Rows s} (ha : Presents a G)
    (hb : Presents b H) (l : ∀ i, (a i).Perm (a' i)) (k : ∀ i, (b i).Perm (b' i)) :
    PairEncoding G H (encodePair a' b') :=
  ⟨a',b',ha.reorder l,hb.reorder k,rfl⟩

@[simp] theorem decode_encode (a : Rows r) (b : Rows s) :
    pairCode.decode (encodePair a b) = some (⟨r,a⟩,⟨s,b⟩) := pairCode.decode_put _

theorem decode_iff {a : Rows r} {b : Rows s} :
    pairCode.decode w = some (⟨r,a⟩,⟨s,b⟩) ↔ w = encodePair a b :=
  pairCode.decode_iff

theorem PairEncoding.orders {r' s' : ℕ} {G' : SimpleGraph (Fin r')}
    {H' : SimpleGraph (Fin s')} (x : PairEncoding G H w) (y : PairEncoding G' H' w) :
    r = r' ∧ s = s' := by
  obtain ⟨a,b,_,_,rfl⟩ := x
  obtain ⟨a',b',_,_,e⟩ := y
  obtain ⟨u,v⟩ := Prod.mk.inj (pairCode.injective e)
  exact ⟨congrArg Sigma.fst u,congrArg Sigma.fst v⟩

theorem PairEncoding.unique {G' : SimpleGraph (Fin r)} {H' : SimpleGraph (Fin s)}
    (x : PairEncoding G H w) (y : PairEncoding G' H' w) : G = G' ∧ H = H' := by
  obtain ⟨a,b,ha,hb,rfl⟩ := x
  obtain ⟨a',b',ha',hb',e⟩ := y
  obtain ⟨u,v⟩ := Prod.mk.inj (pairCode.injective e)
  have u' : a = a' := eq_of_heq (Sigma.mk.inj u).2
  have v' : b = b' := eq_of_heq (Sigma.mk.inj v).2
  subst a' b'
  exact ⟨ha.unique ha',hb.unique hb'⟩

theorem encodePair_length (a : Rows r) (b : Rows s) :
    (encodePair a b).length = (r + 1 + ((Codec.rows r).put a).length) +
      (s + 1 + ((Codec.rows s).put b).length) := by
  simp [encodePair, pairCode, graphCode, indexed, Codec.pair, Nat.add_assoc]

theorem PairEncoding.length_ge (h : PairEncoding G H w) : r+s+2 ≤ w.length := by
  obtain ⟨a,b,_,_,rfl⟩ := h
  rw [encodePair_length]
  omega

theorem graph_length {a : Rows r} (ha : Presents a G) (hr : r ≤ n) :
    r + 1 + ((Codec.rows r).put a).length ≤ 2 * (n+1)^3 := by
  refine le_trans (Nat.add_le_add_left ha.encode_length (r+1)) ?_
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.add_le_add_right hr 1) 3))
  have e : 2 * (r+1)^3 =
      r+1 + (r+1+r*(r+1+r*(r+1))) + (r^3+4*r^2+3*r) := by ring
  rw [e]
  exact Nat.le_add_right _ _

theorem PairEncoding.length_le (h : PairEncoding G H w) (hr : r ≤ n) (hs : s ≤ n) :
    w.length ≤ 4 * (n+1)^3 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  rw [encodePair_length]
  have := Nat.add_le_add (graph_length ha hr) (graph_length hb hs)
  omega

end GIE
