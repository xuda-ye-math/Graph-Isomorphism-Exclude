module

public import GIMachine.First.Quartic.LabelScheme.Branch

@[expose] public section

/-!
# Reading and reusing the action header

The header carries two aligned actions on one faithful domain. It is
shared by the two subproblems. The varying part consists of the active
roster, the actor generators and the common generators.
-/

namespace GI.RAM.First.Quartic.LabelScheme

open GI.Tables GI.Tables.Label Formula Image First.Labels

variable {α : Type} {Γ : Context α} {F : α → Basis} {x : ∀ i, Piece (F i)}

structure Seen (Γ : Context α) (F : α → Basis) : Prop where
  wire : Word Γ (fun i => (F i).wire)
  limit : Num Γ (fun i => (F i).U)
  points : Actions Γ (fun i => (F i).S.base) (fun i => (F i).ρ)
  clusters : Actions Γ (fun i => (F i).S.base) (fun i => (F i).σ)
  parents : Parents Γ (fun i => (F i).P.parent)

theorem Seen.read (h : Word Γ (fun i => (F i).wire)) : Seen Γ F := by
  obtain ⟨hw,hf⟩ := readNat h
  obtain ⟨hs,hu⟩ := readNat hf
  obtain ⟨hn,hv⟩ := readNat hu
  obtain ⟨hm,hx⟩ := readNat hv
  obtain ⟨hp,hc⟩ := readPair hx
  obtain ⟨ha,hb⟩ := readPair hc
  exact ⟨h,hw,⟨hs,hn,ha⟩,⟨hs,hm,hb⟩,hp⟩

structure Visible (Γ : Context α) {F : α → Basis} (x : ∀ i, Piece (F i)) : Prop where
  seen : Seen Γ F
  active : SetWord Γ (fun i => (x i).A)
  actors : Gen Γ (fun i => (F i).S.base) (fun i => (x i).z.actors.gens)
  common : Gen Γ (fun i => (F i).S.base) (fun i => (x i).z.common.gens)

namespace Visible

theorem read {b : α → Bool} (h : Word Γ (fun i => (x i).wire (b i))) :
    Visible Γ x ∧ Num Γ (fun i => bit (b i = true)) := by
  obtain ⟨hf,hr⟩ := readNat h
  obtain ⟨hw,hd⟩ := readPair hr
  obtain ⟨ha,hn⟩ := readPair hd
  obtain ⟨hl,hc⟩ := readPair hn
  refine ⟨⟨Seen.read hw,ha,hl,hc⟩,hf.congr ?_⟩
  intro i
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem key (h : Visible Γ x) (b : Bool) : Word Γ (fun i => (x i).wire b) :=
  (Num.const Γ (if b then 1 else 0)).put.append (writePair h.seen.wire
    (writePair h.active (writePair h.actors h.common)))

theorem reindex {β : Type} (h : Visible Γ x) (e : β → α) :
    Visible (Γ.reindex e) (fun i => x (e i)) :=
  ⟨Seen.read (h.seen.wire.reindex e),h.active.reindex e,
    h.actors.pull e id (fun _ _ => rfl),h.common.pull e id (fun _ _ => rfl)⟩

theorem occupied (h : Visible Γ x) : SetWord Γ (fun i => (x i).occupied) :=
  h.active.parent h.seen.points.degree h.seen.clusters.degree h.seen.parents

theorem localTest (h : Visible Γ x) :
    Num Γ (fun i => bit ((x i).occupied.card ≤ 1)) := by
  apply (bit_isZero (h.occupied.card.sub (Num.const _ 1))).congr
  intro i
  rw [Nat.sub_eq_zero_iff_le]

variable {b : ∀ i, Cut (x i).A} (h : Visible Γ x)
    (hb : SetWord Γ (fun i => (b i).part))
    (hp : ∀ i, Preserves (F i).ρ (x i).M (b i).part)

include h hb

theorem restricted :
    Gen Γ (fun i => (F i).S.base) (fun i =>
      ((x i).z.common.restrict (F i).S (F i).ρ (b i).part).gens) :=
  h.seen.points.restrict h.common hb

theorem intermediate :
    Gen Γ (fun i => (F i).S.base) (fun i =>
      ((x i).z.common.intermediate (F i).S (F i).ρ (b i).part (x i).z.actors).gens) :=
  Gen.join (restricted h hb) h.actors h.seen.points.size

theorem groupTag : Word Γ (fun i => (x i).groupTag (b i)) := by
  have w : Word Γ (fun i => Restriction.groupData (F i).S.base
      ((x i).z.common.intermediate (F i).S (F i).ρ (b i).part (x i).z.actors)) :=
    intermediate h hb
  exact (Num.const Γ 1).put.append (w.length.put.append w)

include hp

theorem low : Visible Γ (fun i => (x i).low (b i) (hp i)) :=
  ⟨h.seen,SetWord.diff h.seen.points.degree h.active hb,h.actors,restricted h hb⟩

theorem high : Visible Γ (fun i => (x i).high (b i) (hp i)) :=
  ⟨h.seen,hb,intermediate h hb,h.common⟩

end Visible

end GI.RAM.First.Quartic.LabelScheme
