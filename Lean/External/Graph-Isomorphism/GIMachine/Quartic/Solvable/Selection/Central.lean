module

public import GIMachine.Quartic.Solvable.Selection.Cosets
public import GIMachine.Quartic.Solvable.Selection.Pick
public import GIMachine.Quartic.Solvable.Evaluate.Interface
public import GIMachine.Quartic.Solvable.Inspect.Compare
public import GIMachine.Quartic.Affine.Operators.Product

@[expose] public section

/-!
# Testing commutation in the linear image

The two products are evaluated on every spanning vector and compared
through the separating linear forms. This remains valid when the
permutation cover has a nontrivial linear kernel.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Selection

open Formula Image GI.FiniteAlgebra
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)

variable {α : Type} {Γ : Context α} {F : α → Frame}

open GI.RAM.Quartic.Operators (pack)
open GI.RAM.Quartic.Inspect (equal)
open GI.Position.Batches GI.RAM.First.Affine.Chart

theorem power {n : α → ℕ} (h : Num Γ n) (b : ℕ) : Num Γ (fun i => n i ^ b) := by
  induction b with
  | zero => exact (Num.const Γ 1).congr fun _ => (pow_zero _).symm
  | succ b ih => exact (ih.mul h).congr fun _ => (pow_succ _ _).symm

variable {s : ∀ i, List (F i).N.G}

def operator (B : Frame) (g : B.N.G) : B.N.action.operators :=
  ⟨_,B.N.action.act_mem g⟩

theorem sameAction (ev : Evaluates) (h : Data Γ F) (g t : ∀ i, (F i).N.G)
    (hg : Scan.Table Γ (fun i => (F i).act (g i)))
    (ht : Scan.Table Γ (fun i => (F i).act (t i))) :
    Num Γ (fun i => bit ((F i).N.action.act (g i) = (F i).N.action.act (t i))) := by
  let a := fun i => (F i).N.coords
  let ρ := fun i => (F i).N.action
  let c := fun i => (ρ i).opCoordinates (F i).N.gens (a i) (F i).N.generated
  have l := pack ρ a (fun i => operator (F i) (g i)) h.width (ev.images h g hg)
  have r := pack ρ a (fun i => operator (F i) (t i)) h.width (ev.images h t ht)
  apply (equal c (fun i => operator (F i) (g i)) (fun i => operator (F i) (t i)) l r).congr
  intro i
  exact congrArg bit (propext Subtype.ext_iff)

theorem productTable (h : Data Γ F) (g t : ∀ i, (F i).N.G)
    (hg : Scan.Table Γ (fun i => (F i).act (g i)))
    (ht : Scan.Table Γ (fun i => (F i).act (t i))) :
    Scan.Table Γ (fun i => (F i).act (g i * t i)) :=
  Word.congr (hg.mul ht h.degree) (fun i => congrArg (Codec.permutation _).put
    (map_mul (F i).act (g i) (t i)).symm)

theorem centralTest (ev : Evaluates) (h : Data Γ F) (hs : Gens Γ F s)
    (g : ∀ i, (F i).N.G) (hg : Scan.Table Γ (fun i => (F i).act (g i))) :
    Num Γ (fun i => bit ((F i).N.centralTest (s i) (g i) = true)) := by
  let n := fun i => (s i).length
  let y := fun z : Σ i, Fin (n i) => (s z.1).get z.2
  let x := fun z : Σ i, Fin (n i) => g z.1
  have d := h.liftFin n
  have hy := hs.entry h.degree
  have hx := hg.liftFin n
  let p := fun i (z : (F i).N.G) =>
    let _ := (F i).N.coords.endomorphisms.decEq
    decide ((F i).N.action.act (g i) * (F i).N.action.act z =
      (F i).N.action.act z * (F i).N.action.act (g i))
  apply all s p hs.count
  apply (sameAction ev d (fun z => y z * x z) (fun z => x z * y z)
    (productTable d y x hy hx) (productTable d x y hx hy)).congr
  intro z
  simp only [p,x,y,LinearRight.act_mul_op,decide_eq_true_eq]

theorem commutingTest (ev : Evaluates) (h : Data Γ F) (hs : Gens Γ F s) :
    Num Γ (fun i => bit ((F i).N.commutingTest (s i) = true)) := by
  let n := fun i => (s i).length
  exact all s (fun i => (F i).N.centralTest (s i)) hs.count
    (centralTest ev (h.liftFin n) (hs.liftFin n)
      (fun z => (s z.1).get z.2) (hs.entry h.degree))

theorem centralList (ev : Evaluates) (h : Data Γ F) (hs : Gens Γ F s)
    (hi : ∀ i, ((F i).N.central (listGroup (s i))).index ≤ (F i).N.dimension ^ 29) :
    Gens Γ F (fun i => (F i).N.centralList (s i)) := by
  let K := fun i => (F i).N.central (listGroup (s i))
  let f := fun i => (F i).act
  have hm : Seed.Matches Γ (fun i => cosets (K i)) (fun _ => QuotientGroup.mk 1) f := by
    intro β Δ e port hp x y hx hy
    have d := h.pull e port hp
    have inv : Scan.Table Δ (fun z => (F (e z)).act (y z)⁻¹) :=
      Word.congr (hy.inv d.degree) (fun z => congrArg (Codec.permutation _).put
        (map_inv (F (e z)).act (y z)).symm)
    apply (centralTest ev d (hs.pull e port hp) (fun z => x z * (y z)⁻¹)
      (productTable d x (fun z => (y z)⁻¹) hx inv)).congr
    intro z
    exact congrArg bit (propext (((F (e z)).N.centralTest_iff _ _).trans
      (cosets_iff (K (e z)) (x z) (y z)).symm))
  apply Gens.compact _ h.degree
  exact small_word K f (fun i => (F i).N.gens) (fun i => (F i).N.centralTest (s i))
    (fun i => (F i).N.centralTest_iff (s i)) h.degree (power h.dimension 29) h.gens hi hm

end GI.RAM.First.Quartic.Inflation.Solvable.Selection
