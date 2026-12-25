module

public import GIReduce.Table.Fixed.Joint.Bounds
public import GIReduce.Table.Fixed.Joint.Stabilizer

@[expose] public section

/-!
# Alternating labels from explicit simple coordinates

Each natural factor contributes one cluster in each column. The
degree of each cluster is bounded by the composition-factor parameter.
Only the active letters are split. Comparing the two columns gives an
inner automorphism, so there is no further parity condition.
-/

namespace GI.Tables.Fixed.Joint

open GI.ChiefStep GI.Tables.Label GI.Tables.Label.Decode

variable {H : Type} [Group H] {s d N k e : ℕ} {x : Section d s H}

theorem Section.active_positive {n : ℕ} {ρ : RightAction x.acting (Fin n)} {A : Finset (Fin n)}
    (h : 1 < x.degree) (hf : x.D ⊓ ρ.atPoints A ≤ x.L) : 1 ≤ A.card := by
  by_contra hn
  have ha : A = ∅ := Finset.card_eq_zero.mp (by omega)
  have he (j : Fin x.degree) : j = x.origin := by
    obtain ⟨g,hg,rfl⟩ := x.transitive_upper j
    exact hf ⟨hg,(ρ.mem_atPoints A g).mpr (by simp [ha])⟩
  have hz := (he ⟨0,by omega⟩).trans (he ⟨1,h⟩).symm
  exact Nat.zero_ne_one (congrArg Fin.val hz)

structure LettersFactor (x : Section d s H) where
  count : ℕ
  positive : 1 ≤ count
  v : ℕ
  large : 7 ≤ v
  coordinates : sectionGroup x.B x.U ≃* (Fin count → Alt v)

namespace LettersFactor

variable (z : LettersFactor x) (hd : 5 ≤ d) (hw : x.Wide N k)

theorem enough : 5 ≤ Nat.card (Fin z.v) := by rw [Nat.card_fin]; have := z.large; omega

include hd in
theorem degree : z.v ≤ d := by
  have : IsSimpleGroup (Alt z.v) := alternatingGroup.isSimpleGroup z.enough
  have : Nontrivial (Fin z.v) := Fin.nontrivial_iff_two_le.mpr (by have := z.large; omega)
  obtain ⟨f,hf⟩ := x.embeds z.coordinates z.positive
  have he := Nat.card_le_card_of_injective f hf
  have h₂ := two_mul_nat_card_alternatingGroup (α := Fin z.v)
  rw [Nat.card_perm,Nat.card_fin] at h₂ he
  unfold Alt at he
  by_contra! hv
  have h₃ := Nat.factorial_le hv
  rw [Nat.factorial_succ] at h₃
  have h₄ := Nat.mul_lt_mul_of_pos_right (show 2 < d+1 by omega) (Nat.factorial_pos d)
  omega

def column : Column x :=
  letI : IsSimpleGroup (Alt z.v) := alternatingGroup.isSimpleGroup z.enough
  letI : Group.IsPerfect (Alt z.v) := GI.Alternating.perfect z.enough
  let δ := x.conjugation z.coordinates
  let A := Marks.marked (x.M z.coordinates)
  let ρ := Letters.points z.large δ
  have hf : x.D ⊓ ρ.atPoints A ≤ x.L := by
    intro g hg
    apply (x.code_mem z.coordinates g hg.1).mp
    exact Marks.detect (x.M z.coordinates) z.large δ g _
      (x.conjugate_inner z.coordinates g hg.1) hg.2
  { n := z.count * z.v
    points := ρ
    m := z.count
    parents := Letters.parents z.large δ
    layer := Letters.layer z.large δ
    active := A
    width := 20 * (1 + Nat.clog 2 x.n)
    mode := .letters (fun i => (Letters.short z.large δ i).trans (z.degree hd))
      (Marks.thin (x.M z.coordinates) (x.coordinate_index z.coordinates))
    positive := Section.active_positive (by have := hw.long; omega) hf
    stable := preserves_of_act fun g hg =>
      Marks.stable (x.M z.coordinates) z.large δ g (x.M_stable z.coordinates g hg)
    detect := hf }

def labels := (z.column hd hw).labels

theorem shape (hn : 16 ≤ N) (ht : x.n ≤ N ^ 4) (hs : Factor.ShortPower x.B x.U N)
    (he : 1 ≤ e) : Shape (z.labels hd hw) N e := by
  have : IsSimpleGroup (Alt z.v) := alternatingGroup.isSimpleGroup z.enough
  have : Group.IsPerfect (Alt z.v) := GI.Alternating.perfect z.enough
  have hl := x.width z.coordinates hs
  have hp : d + 2 ≤ (Scales.mk d).P := (Scales.mk d).degree_le_P
  have hv := (z.degree hd).trans ((Nat.le_add_right d 2).trans hp)
  have hc : 1 < x.n := lt_of_lt_of_le (lt_of_le_of_lt (by omega) hw.long)
    (x.orbits.layer.count_le x.a)
  exact ⟨Shape.points hn hl (hv.trans (Nat.le_self_pow (by omega : e ≠ 0) _)),
    Shape.letters hn hl hc ht⟩

end LettersFactor

end GI.Tables.Fixed.Joint
