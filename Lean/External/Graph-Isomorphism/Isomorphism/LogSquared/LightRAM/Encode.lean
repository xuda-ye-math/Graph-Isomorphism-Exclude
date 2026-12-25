module

public import Isomorphism.LogSquared.LightRAM.Columns
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Columns

@[expose] public section

/-! # Construct the extension rows without enumerating the field -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.RAM.Quartic GI.Faithful
open Mixed.Replay (wrap receipts)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}


namespace Wire

theorem write {n m : α → ℕ} (f : ∀ i, Fin (n i) → Fin (m i) → (x i).B.F)
    (hn : Num Γ n)
    (entry : Word (Γ.bindFin n)
      (fun z => Elimination.row ((x z.1).probes (m z.1)) (f z.1 z.2))) :
    Word Γ (fun i => Elimination.rows ((x i).probes (m i)) (List.ofFn (f i))) := by
  let l := fun i => List.finRange (n i)
  let k := fun i => (l i).length
  have len : Num Γ k := hn.congr fun _ => List.length_finRange.symm
  simp only [List.ofFn_eq_map]
  apply Elimination.map_rows (p := fun i => (x i).B.p) (V := fun i => Fin (m i) → (x i).B.F)
    (cs := fun i => (x i).probes (m i)) (l := l) f len
  apply entry.pull (Δ := Γ.bindFin k) (fun z => ⟨z.1,(l z.1).get z.2⟩) id
  rintro (_|j) z
  · change Γ.bind.val none (z.1,z.2.val) = Γ.bind.val none (z.1,((l z.1).get z.2).val)
    simp only [l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  rfl

theorem imagesWord (n : Num Γ (fun i => (x i).N.n))
    (entry : Word (Γ.bindFin fun i => (x i).N.n)
      (fun z => Elimination.row ((x z.1).probes (x z.1).dim)
        ((x z.1).frame ((x z.1).N.b z.2)))) :
    Word Γ (fun i => (x i).images) :=
  write (x := x) (fun i j => (x i).frame ((x i).N.b j)) n entry

theorem coefficientWord (n : Num Γ (fun i => (x i).N.n)) (m : Num Γ (fun i => (x i).N.m))
    (entry : Word ((Γ.bindFin fun i => (x i).N.m).bindFin fun z => (x z.1).N.n)
      (fun z => (x z.1.1).vector ((x z.1.1).coefficient z.1.2 z.2))) :
    Word Γ (fun i => (x i).coefficients) := by
  let c := fun i => (x i).N.m
  apply Archive.array (n := c) (xs := fun i => (x i).columns) (f := id) m
  exact write (Γ := Γ.bindFin c) (x := x ∘ Sigma.fst)
    (fun z k => (x z.1).N.b.equivFun ((x z.1).coefficient z.2 k)) (n.liftFin c) entry

end Wire

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
