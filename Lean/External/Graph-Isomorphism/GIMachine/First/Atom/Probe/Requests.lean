module

public import GIMachine.First.Atom.Probe.State
public import GIMachine.First.Atom.Pointwise.Points

@[expose] public section

/-!
# The two coordinate lists of commutation requests

For each orbit representative, the identity and every signed generator
give a pair of point images. Both coordinate lists are produced from
the same ordered list of products.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe

open Formula Image

def products (v : View) (s : List v.G) (x : v.X) : List v.G :=
  (Sift.orbitReps v.D.ρ x s).flatMap fun r => (1 :: Sift.letters s).map (r * ·)

def Points {α : Type} (Γ : Context α) (v : α → View) (l : ∀ a, List (v a).X) :=
  Word Γ (fun a => Codec.nat.list.put ((l a).map fun x => ((v a).e x).val))

theorem source (v : View) (s : List v.G) (x y : v.X) :
    (v.D.requests x s y).map Prod.fst = (products v s x).map (v.D.ρ.act x) := by
  simp only [Service.Domain.requests, products, List.map_flatMap, List.map_map, Function.comp_def]

theorem destination (v : View) (s : List v.G) (x y : v.X) :
    (v.D.requests x s y).map Prod.snd = (products v s x).map (v.D.ρ.act y) := by
  simp only [Service.Domain.requests, products, List.map_flatMap, List.map_map, Function.comp_def]

variable {α : Type} {Γ : Context α} (v : α → View)
    (s : ∀ a, List (v a).G) (x : ∀ a, (v a).X) (g : ∀ a, (v a).G)

theorem product_row (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    PermList Γ (fun a => (s a).map fun u => (v a).act (g a * u)) := by
  let k := fun a => (s a).length
  have h := product (fun z : Σ a, Fin (k a) => v z.1) (fun z => g z.1)
    (fun z => (s z.1).get z.2) (hn.liftFin k) (hg.liftFin k) (read v s hn hs)
  exact mapTables (l := s) (fun a u => (v a).act (g a * u)) (length v s hs) h

theorem products_list (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val)) :
    PermList Γ (fun a => (products (v a) (s a) (x a)).map (v a).act) := by
  let t := fun a => 1 :: Sift.letters (s a)
  let r := fun a => Sift.orbitReps (v a).D.ρ (x a) (s a)
  let k := fun a => (r a).length
  have ht : PermList Γ (fun a => (t a).map (v a).act) := by
    apply Word.congr ((hs.letters hn).cons (Scan.Table.identity hn))
    intro a
    simp only [t,Sift.letters,List.map_cons,List.map_append,List.map_map,
      Function.comp_def, map_inv, map_one]
  have hr := orbit v s x hn hs hx
  have row := product_row (fun z : Σ a, Fin (k a) => v z.1) (fun z => t z.1)
    (fun z => (r z.1).get z.2) (hn.liftFin k) (ht.liftFin k) (read v r hn hr)
  apply Word.congr (collect (l := r) (fun a g =>
    (t a).map (fun u => (v a).act (g*u))) (length v r hr) row)
  intro a
  simp only [products, r, t, List.map_flatMap, List.map_map, Function.comp_def]

theorem images (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val)) :
    Points Γ v (fun a => (s a).map ((v a).D.ρ.act (x a))) := by
  let k := fun a => (s a).length
  have hl := length v s hs
  have h := move (fun z : Σ a, Fin (k a) => v z.1) (fun z => x z.1)
    (fun z => (s z.1).get z.2) (hn.liftFin k) (hx.liftFin k) (read v s hn hs)
  have fields := Restrict.map_fields_word (l := s)
    (f := fun a u => ((v a).e ((v a).D.ρ.act (x a) u)).val) hl h
  apply (hl.put.append fields).congr
  intro a
  change _ = Codec.nat.put (((s a).map ((v a).D.ρ.act (x a))).map
    (fun z => ((v a).e z).val)).length ++ _
  simp only [List.length_map, List.map_map, Function.comp_def]
  rfl

theorem requests (y : ∀ a, (v a).X)
    (hn : Num Γ (fun a => (v a).n)) (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hy : Num Γ (fun a => ((v a).e (y a)).val)) :
    Points Γ v (fun a => ((v a).D.requests (x a) (s a) (y a)).map Prod.fst) ∧
    Points Γ v (fun a => ((v a).D.requests (x a) (s a) (y a)).map Prod.snd) := by
  let t := fun a => products (v a) (s a) (x a)
  have ht := products_list v s x hn hs hx
  constructor
  · apply Word.congr (images v t x hn ht hx)
    intro a
    simp only [source, t]
  · apply Word.congr (images v t y hn ht hy)
    intro a
    simp only [destination, t]

end GI.RAM.First.Atom.Probe
