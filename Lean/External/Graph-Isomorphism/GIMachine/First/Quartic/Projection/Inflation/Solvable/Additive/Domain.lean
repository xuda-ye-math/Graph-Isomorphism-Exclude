module

public import GIReduce.Algebra.Finite.Affine.Add
public import GIMachine.First.Quartic.Projection.Wide.Paired
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Numbering the ordered translation action

The coordinate index is the outer loop. Each block contains all residues
in increasing order, so the numbering agrees with the base passed to the
paired sifting procedure. Translation by a vector is the inverse of its
visible permutation because the underlying action is on the right.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Additive

open Formula Image Atom GI.FiniteAlgebra GI.FiniteAlgebra.Transport

section Numbering

variable (e p : ℕ) [NeZero p]

def residue : ZMod p ≃ Fin p where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun i := i.val
  left_inv := ZMod.natCast_zmod_val
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

def number : Fin e × ZMod p ≃ Fin (e*p) :=
  ((Equiv.refl _).prodCongr (residue p)).trans finProdFinEquiv

theorem number_val (i : Fin e) (b : ZMod p) :
    (number e p (i,b)).val = b.val + p*i.val := rfl

theorem number_cast (i : Fin e) (j : Fin p) :
    number e p (i,(j.val : ZMod p)) = finProdFinEquiv (i,j) := by
  apply Fin.ext
  rw [number_val, ZMod.val_natCast_of_lt j.isLt]
  rfl

theorem order : (additivePoints e p).map (number e p) = List.finRange (e*p) := by
  have h : (additivePoints e p).map (number e p) =
      (List.ofFn fun i : Fin e => List.ofFn fun j : Fin p => finProdFinEquiv (i,j)).flatten := by
    simp only [additivePoints, SProd.sprod, List.product, List.map_flatten, List.map_map,
      Function.comp_def, number_cast, List.ofFn_eq_map, List.flatMap_def]
  rw [h, show List.finRange (e*p) = List.ofFn (id : Fin (e*p) → Fin (e*p)) by
    rw [List.ofFn_eq_map, List.map_id], List.ofFn_mul]
  congr 2
  funext i
  congr 1
  funext j
  apply Fin.ext
  change j.val + p*i.val = i.val*p + j.val
  rw [Nat.mul_comm, Nat.add_comm]

abbrev view : View where
  G := VectorGroup e p
  X := Fin e × ZMod p
  D := {
    ρ := translations e p
    faithful := translations_faithful e p
    points := additivePoints e p
    covers := additivePoints_all e p
    nodup := List.Nodup.of_map (number e p) (by rw [order]; exact List.nodup_finRange _) }
  n := e*p
  e := number e p
  order := order e p

theorem shift (g : VectorGroup e p) (i : Fin e) (b : ZMod p) :
    ((view e p).act g)⁻¹ (number e p (i,b)) = number e p (i,b + g.toAdd i) := by
  rw [← map_inv]
  change (view e p).act g⁻¹ ((view e p).e (i,b)) = _
  rw [View.agrees, map_inv, RightAction.inv_toPerm_apply]
  rfl

theorem entry (g : VectorGroup e p) (u : Fin (e*p)) :
    (((view e p).act g)⁻¹ u).val =
      (u.val % p + (g.toAdd u.divNat).val) % p + p * (u.val / p) := by
  have he : number e p (u.divNat, (u.modNat.val : ZMod p)) = u :=
    (number_cast e p u.divNat u.modNat).trans (finProdFinEquiv.apply_symm_apply u)
  have h := shift e p g u.divNat (u.modNat.val : ZMod p)
  rw [he] at h
  rw [h, number_val, ZMod.val_add, ZMod.val_natCast_of_lt u.modNat.isLt]
  rfl

end Numbering

variable {α : Type} {Γ : Context α} {e p : α → ℕ}

theorem mod_num (he : Num Γ e) (hp : Num Γ p) : Num Γ (fun a => e a % p a) :=
  (he.sub (hp.mul (Prime.divide he hp))).congr (fun _ => Nat.mod_eq_sub_mul_div.symm)

variable [∀ a, NeZero (p a)] (g : ∀ a, VectorGroup (e a) (p a))

theorem table (he : Num Γ e) (hp : Num Γ p)
    (hg : Num (Γ.bindFin e) (fun z => ((g z.1).toAdd z.2).val)) :
    Scan.Table Γ (fun a => (view (e a) (p a)).act (g a)) := by
  let n := fun a => e a * p a
  have hn := he.mul hp
  have hi := Num.finIndex Γ n
  have hq := hp.liftFin n
  have hk := Prime.divide hi hq
  have hv : Num (Γ.bindFin n) (fun z => ((g z.1).toAdd z.2.divNat).val) := by
    apply (hk.add (Num.const _ 1)).ones.letWord
    refine hg.pull (Δ := (Γ.bindFin n).adjoin _)
      (fun z => ⟨z.1,z.2.divNat⟩) (fun k => match k with
      | none => none
      | some k => some (some k)) ?_
    rintro (_|_) _ <;> rfl
  have hs := (mod_num ((mod_num hi hq).add hv) hq).add (hq.mul hk)
  have ht : Scan.Table Γ (fun a => ((view (e a) (p a)).act (g a))⁻¹) :=
    Scan.table hn (hs.congr fun z => (entry _ _ (g z.1) z.2).symm)
  apply Word.congr (ht.inv hn)
  intro a
  simp only [inv_inv]

end GI.RAM.First.Quartic.Inflation.Solvable.Additive
