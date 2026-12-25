module

public import Isomorphism.Quartic.Affine.Induced.Input
public import Isomorphism.First.Alternative.Short.Pullback.Coset
public import GIMachine.Quartic.Affine.Induced.Numbered

@[expose] public section

/-!
# Lifting the short answer with its ordered kernel

Paired sifting is performed on the original base and the short
permutation numbering. The two presence tests are independent so the
short operation may use a default constraint on the empty branch.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.ShortRead.Pullback (coset)

variable {b : ℕ}

theorem Pull.result (z : Pull b) (E : Short.Engine) :
    z.output E =
      if bit (z.allowed = none) = 1 then [false] else
      if bit (z.answer E = none) = 1 then [false] else
        true :: coset z.u ((z.M.lifts z.f).pull 1 (defaultCoset (z.answer E))) := by
  classical
  unfold Pull.output
  cases he : z.allowed with
  | none => rw [ite_eq_left (bit_true rfl)]; rfl
  | some c =>
    rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none c))]
    have ha : z.answer E = (Short.run (z.M.image z.f) c E).1 := by
      rw [Pull.answer,Pull.target,he,default_some,Pull.source]
    rw [Frame.solve,Frame.pull]
    change Solvable.reply z.u ((z.M.lifts z.f).pullAnswer 1
      (Short.run (z.M.image z.f) c E).1) = _
    rw [← ha]
    cases z.answer E with
    | none => rw [ite_eq_left (bit_true rfl)]; rfl
    | some y =>
      rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none y))]
      rfl

namespace Known

variable {α : Type} {Γ : Context α} {z : α → Pull b}

theorem pull (h : Known Γ z) (q : ∀ a, GeneratorCoset (Perm (z a).n))
    (hq : Word Γ (fun a => (Payload.cosetCodec (z a).n).put (q a))) :
    Word Γ (fun a => coset (z a).u (((z a).M.lifts (z a).f).pull 1 (q a))) := by
  let u := fun a => (z a).u
  let f := fun a => (z a).f
  let t := fun a => MonoidHom.id (Perm (z a).n)
  let s := fun a => (z a).M.all
  have hu : Word Γ (fun a => coset (u a) (s a)) := by
    apply Word.congr (Word.append h.gens (Scan.Table.identity h.degree))
    intro a
    simp only [coset,s,u,Frame.all,GeneratorCoset.project,map_one]
    rfl
  have ht : Word Γ (fun a => coset (t a) (q a)) := by
    apply hq.congr
    intro a
    simp only [coset,t,projected_id]
  have hw := ShortRead.Pullback.pull u t (fun a => (z a).view.faithful)
    (fun _ => Function.injective_id) f s q h.degree h.width hu h.source ht
  apply hw.congr
  intro a
  rw [(z a).view.lifts_eq]
  rfl

theorem answer (h : Known Γ z) (E : Short.Engine)
    (hr : Word Γ (fun a => Meet.tag ((z a).answer E))) :
    Word Γ (fun a => (z a).output E) := by
  have hc := (tag_data _ h.width h.allowed).1
  obtain ⟨ha,hb⟩ := tag_data _ h.width hr
  have yes := (Word.bit Γ true).append (h.pull _ hb)
  have no := Word.bit Γ false
  exact (Word.iteEq hc (Num.const _ 1) no (Word.iteEq ha (Num.const _ 1) no yes)).congr
    fun a => ((z a).result E).symm

end Known
end GI.RAM.First.Quartic.Inflation.Affine.Induced
