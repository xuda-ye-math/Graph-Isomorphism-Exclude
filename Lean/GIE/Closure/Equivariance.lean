module

public import GIE.Closure.Stable

@[expose] public section

/-! # The singleton set is transported exactly, including permutations of seed names -/

noncomputable section
namespace GIE.Closure

open Equiv

variable {V W C D : Type}

variable {P : Relation V} {Q : Relation W} {c : V → C} {d : W → C}
  {L : V → V → D} {M : W → W → D} {A : V → Prop} {B : W → Prop}

def Preserves (e : V ≃ W) (P : Relation V) (Q : Relation W) :=
  ∀ x y, P x y ↔ Q (e x) (e y)

theorem Preserves.symm {e : V ≃ W} (h : Preserves e P Q) : Preserves e.symm Q P := by
  intro x y
  simpa using (h (e.symm x) (e.symm y)).symm

theorem start_maps (e : V ≃ W) (hc : ∀ x, c x = d (e x)) (ha : ∀ x, A x ↔ B (e x)) :
    Preserves e (start c A) (start d B) :=
  fun x y => by simp only [start,hc,ha,e.injective.eq_iff]

theorem balanced_maps (e : V ≃ W) (hp : Preserves e P Q)
    (hl : ∀ x y, L x y = M (e x) (e y)) {x y} (h : balanced L P x y) :
    balanced M Q (e x) (e y) := by
  obtain ⟨u,b⟩ := h
  refine ⟨(e.symm.trans u).trans e,fun v => ?_⟩
  obtain ⟨z,rfl⟩ := e.surjective v
  simp only [Equiv.trans_apply,e.symm_apply_apply]
  exact ⟨(hp _ _).mp (b z).1,(hl _ _).symm.trans ((b z).2.trans (hl _ _))⟩

theorem refine_maps (e : V ≃ W) (hp : Preserves e P Q)
    (hl : ∀ x y, L x y = M (e x) (e y)) :
    Preserves e (refine L P) (refine M Q) := by
  intro x y
  have b : ∀ x y, M x y = L (e.symm x) (e.symm y) :=
    fun x y => by simpa using (hl (e.symm x) (e.symm y)).symm
  refine and_congr (hp x y) ⟨balanced_maps e hp hl,fun h => ?_⟩
  simpa using balanced_maps _ hp.symm b h

theorem split_maps (t : ℕ) (e : V ≃ W) (hp : Preserves e P Q) :
    Preserves e (split t P) (split t Q) := by
  intro x y
  rw [split,split,hp x y,e.injective.eq_iff,through e (hp x)]

theorem rounds_map (e : V ≃ W) (hc : ∀ x, c x = d (e x))
    (hl : ∀ x y, L x y = M (e x) (e y)) (ha : ∀ x, A x ↔ B (e x)) (t i : ℕ) :
    Preserves e (rounds (step L t) (start c A) i) (rounds (step M t) (start d B) i) := by
  induction i with
  | zero => exact start_maps e hc ha
  | succ i ih => exact split_maps t e (refine_maps e ih hl)

theorem maps (e : V ≃ W) (hc : ∀ x, c x = d (e x))
    (hl : ∀ x y, L x y = M (e x) (e y)) (ha : ∀ x, A x ↔ B (e x)) (t : ℕ) :
    Preserves e (final c L t A) (final d M t B) := by
  rw [final,final,Nat.card_congr (e.prodCongr e)]
  exact rounds_map e hc hl ha t _

theorem named (e : V ≃ W) (h : Preserves e P Q) (x : V) : point P x ↔ point Q (e x) := by
  constructor
  · intro hx y hy
    obtain ⟨v,rfl⟩ := e.surjective y
    exact congrArg e (hx _ ((h _ _).mpr hy))
  · exact fun hx y hy => e.injective (hx _ ((h _ _).mp hy))

theorem equivariant (e : V ≃ W) (hc : ∀ x, c x = d (e x))
    (hl : ∀ x y, L x y = M (e x) (e y)) (ha : ∀ x, A x ↔ B (e x)) (t : ℕ) (x : V) :
    cl c L t A x ↔ cl d M t B (e x) := named e (maps e hc hl ha t) x

end GIE.Closure
