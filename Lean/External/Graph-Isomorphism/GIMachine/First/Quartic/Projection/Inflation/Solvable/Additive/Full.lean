module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Additive.Fiber
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIReduce.Algebra.Finite.Affine.Full

@[expose] public section

/-!
# Full translations and corrected generators

Use the given commutator generators as a list in their subgroup. For
each original generator solve one negative displacement equation. Its
representative corrects that generator on the right. A final call solves
the target equation and contributes the ordered translation kernel.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Additive

open Formula Image Atom GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.RAM.Quartic

theorem member_projection {G : Type} [Group G] (S : Subgroup G) (l : List G)
    (hl : listGroup l = S) : (asMembers S l hl).map S.subtype = l := by
  rw [asMembers, List.map_map]
  exact (List.attach_map_val (l := l) (f := id)).trans (List.map_id _)

theorem full_bits {G : Type} [Group G] {n : ℕ} (u : G →* GI.Faithful.Perm n)
    (s : List G) (aux : G → commutator G) (r : Option (GeneratorCoset (commutator G))) :
    (if bit (r = none) = 1 then [false]
     else [true] ++ ((Codec.permutation n).list.put
       (s.map (fun g => u (g * (aux g).val)) ++
        (generators r).map (u.comp (commutator G).subtype)) ++
        (Codec.permutation n).put (u.comp (commutator G).subtype (representative r)))) =
      reply u (r.map fun b => ⟨corrected s aux b.generators,b.rep.val⟩) := by
  cases r with
  | none => rw [ite_eq_left (bit_true rfl)]; rfl
  | some b =>
    rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none b))]
    simp only [reply, Option.map_some, generators, representative, Option.getD_some,
      GeneratorCoset.project, GI.Faithful.Payload.cosetCodec, Codec.pair, Codec.option, Codec.via,
      Transport.corrected, List.map_append, List.map_map, Function.comp_def]
    rfl

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    (c : ∀ a, Coordinates (ZMod (p a)) (V a))

theorem negative (y : ∀ a, V a) (hp : Num Γ p)
    (hy : Word Γ (fun a => Affine.row (c a) (y a))) :
    Word Γ (fun a => Affine.row (c a) (-y a)) := by
  let e := fun a => (c a).tests.length
  let f := fun a (u : V a →ₗ[ZMod (p a)] ZMod (p a)) => u (y a)
  have hw : Word Γ (fun a => Coeff.vector (c a).tests (f a)) := hy
  have he := Coeff.get (hw.liftFin e) (j := Sigma.snd) (Num.finIndex Γ e)
  apply Coeff.write_vector (v := fun a u => u (-y a)) (Coeff.width hw)
  exact (he.neg (hp.liftFin e)).congr fun _ => (map_neg _ _).symm

variable (v : α → View) (f : ∀ a, (v a).G → V a)
    (ds : ∀ a, List (v a).G) (hd : ∀ a, listGroup (ds a) = commutator (v a).G)
    (hp : Num Γ p) (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (ds a).map (v a).act))
    (hf : Word Γ (fun a => Affine.rows (c a) ((ds a).map (f a))))

include hp hn hs hf

set_option maxHeartbeats 600000 in
theorem translate (y : ∀ a, V a) (hy : Word Γ (fun a => Affine.row (c a) (y a))) :
    Word Γ (fun a => reply ((v a).act.comp (commutator (v a).G).subtype)
      (translationFiber (c a) (v a).D.ρ (v a).D.points (f a) (ds a) (hd a) (y a))) := by
  let D := fun a => commutator (v a).G
  let t := fun a => asMembers (D a) (ds a) (hd a)
  let w := fun a => (v a).restrict (D a)
  have ht : PermList Γ (fun a => (t a).map (w a).act) := by
    apply Word.congr hs
    intro a
    exact congrArg (Codec.permutation _).list.put ((congrArg (List.map (v a).act)
      (member_projection (D a) (ds a) (hd a))).symm.trans List.map_map)
  have hx : Word Γ (fun a => Affine.rows (c a) ((t a).map fun x => f a x.val)) := by
    apply hf.congr
    intro a
    exact congrArg (Affine.rows (c a)) ((congrArg (List.map (f a))
      (member_projection (D a) (ds a) (hd a))).symm.trans List.map_map)
  exact fiber c w t (fun a x => f a x.val) hp hn ht hx y hy

variable (s : ∀ a, List (v a).G) (hg : PermList Γ (fun a => (s a).map (v a).act))
    (hoff : Word Γ (fun a => Affine.rows (c a) ((s a).map (f a))))

include hg hoff

set_option maxHeartbeats 600000 in
theorem corrections (hc : Num Γ (fun a => (c a).tests.length)) :
    PermList Γ (fun a => (s a).map fun g => (v a).act
      (g * (correction (f a) (translationFiber (c a) (v a).D.ρ (v a).D.points
        (f a) (ds a) (hd a)) g).val)) := by
  let l := fun a => (s a).length
  let g := fun z : Σ a, Fin (l a) => (s z.1).get z.2
  let b := fun z : Σ a, Fin (l a) => f z.1 (g z)
  let D := fun a => commutator (v a).G
  let L := fun a => translationFiber (c a) (v a).D.ρ (v a).D.points (f a) (ds a) (hd a)
  have ht := offsets c v s f hoff
  have hw : Word (Γ.bindFin l) (fun z => Affine.row (c z.1) (b z)) :=
    Coeff.row (hc.liftFin l) (ht.liftFin l) (i := Sigma.snd) (Num.finIndex Γ l)
  have hb := negative (Γ := Γ.bindFin l) (V := fun z => V z.1) (p := fun z => p z.1)
    (fun z => c z.1) b (hp.liftFin l) hw
  have hy := translate (Γ := Γ.bindFin l) (V := fun z => V z.1) (p := fun z => p z.1)
    (fun z => c z.1) (fun z => v z.1) (fun z => f z.1) (fun z => ds z.1) (fun z => hd z.1)
    (hp.liftFin l) (hn.liftFin l) (hs.liftFin l) (hf.liftFin l) (fun z => -b z) hb
  have hk := (parts (Γ := Γ.bindFin l) (fun z => (v z.1).act.comp (D z.1).subtype)
    (fun z => L z.1 (-b z)) (hn.liftFin l) hy).2
  have hu := Probe.entries (l := s) (f := fun a => (v a).act) hg hn
  apply Probe.mapTables (l := s) _ (Coeff.rows ht)
  apply Word.congr (hu.mul hk (hn.liftFin l))
  intro z
  dsimp only
  rw [map_mul]
  rfl

set_option maxHeartbeats 600000 in
theorem fullWord (y : ∀ a, V a) (hy : Word Γ (fun a => Affine.row (c a) (y a))) :
    Word Γ (fun a => reply (v a).act (full (f a) (s a)
      (translationFiber (c a) (v a).D.ρ (v a).D.points (f a) (ds a) (hd a)) (y a))) := by
  let D := fun a => commutator (v a).G
  let w := fun a => (v a).act.comp (D a).subtype
  let L := fun a => translationFiber (c a) (v a).D.ρ (v a).D.points (f a) (ds a) (hd a)
  have hc : Num Γ (fun a => (c a).tests.length) :=
    (Restrict.count_num hy).congr (fun _ => List.length_map _)
  have hl := corrections c v f ds hd hp hn hs hf s hg hoff hc
  have ht := translate c v f ds hd hp hn hs hf y hy
  have ha := absent w (fun a => L a (y a)) ht
  obtain ⟨hk,hr⟩ := parts w (fun a => L a (y a)) hn ht
  apply (Word.iteEq ha (Num.const Γ 1) (Word.bit Γ false)
    ((Word.bit Γ true).append (Word.append (hl.append hk) hr))).congr
  intro a
  exact full_bits (v a).act (s a) (correction (f a) (L a)) (L a (y a))

end GI.RAM.First.Quartic.Inflation.Solvable.Additive
