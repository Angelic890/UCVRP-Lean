import UCVRP.Prices
noncomputable section
namespace UC
open List
variable {ι : Type*}
structure Space (ι : Type*) where
  o : ι
  c : ι → ι → ℝ
  nn : ∀ x y, 0 ≤ c x y
  refl : ∀ x, c x x = 0
  sym : ∀ x y, c x y = c y x
  tri : ∀ x y z, c x z ≤ c x y + c y z
noncomputable def tot (d : ι → ℝ) (l : List ι) := (l.map d).sum
@[simp] lemma tnil (d : ι → ℝ) : tot d [] = 0 := rfl
@[simp] lemma tcons (d : ι → ℝ) (i : ι) (l : List ι) :
    tot d (i::l) = d i + tot d l := by simp [tot]
@[simp] lemma tapp (d : ι → ℝ) (l k : List ι) :
    tot d (l++k) = tot d l + tot d k := by simp [tot]
lemma tperm (d : ι → ℝ) {l k : List ι} (p : l.Perm k) : tot d l = tot d k :=
  (p.map d).sum_eq
lemma tsum (f q : ι → ℝ) (l : List ι) :
    tot (fun i => f i + q i) l = tot f l + tot q l := sum_map_add
def demand (d : ι → ℝ) := ∀ i, 0 ≤ d i ∧ d i ≤ 1
namespace Space
variable (G : Space ι)
noncomputable def h (v : ι) := 2*G.c G.o v
noncomputable def walk (x : ι) : List ι → ℝ
| [] => G.c x G.o
| i::xs => G.c x i + walk i xs
noncomputable def cost (l : List ι) := G.walk G.o l
@[simp] lemma empty : G.cost [] = 0 := G.refl _
@[simp] lemma alone (i : ι) : G.cost [i] = G.h i := by
  simp only [cost,walk,h]; rw [G.sym i G.o]; ring
lemma reach (a b : ι) (p : List ι) :
    G.walk a p ≤ G.c a b + G.walk b p := by
  cases p with
  | nil => exact G.tri a b _
  | cons i t => simp only [walk]; linarith [G.tri a b i]
lemma shortest (a : ι) (l : List ι) : G.c a G.o ≤ G.walk a l := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons i t ih => rw [walk]; linarith [G.tri a i G.o,ih i]
lemma double (v : ι) (l k : List ι) :
    G.cost (l.reverse ++ v::k)=G.walk v l+G.walk v k := by
  induction l generalizing v k with
  | nil => simp only [reverse_nil,nil_append,cost,walk,G.sym G.o v]
  | cons i t ih =>
    rw [reverse_cons,append_assoc,singleton_append,ih,walk,walk,G.sym v i]; ring

inductive Sol (d : ι → ℝ) : List ι → ℝ → Prop
| route {p : List ι} (ok : tot d p ≤ 1) : Sol d p (G.cost p)
| pair {p q : List ι} {e f : ℝ} : Sol d p e → Sol d q f → Sol d (p++q) (e+f)
| weaken {p q : List ι} {e f : ℝ} : Sol d p e → Perm p q → e ≤ f → Sol d q f

variable {G} {d : ι → ℝ} {p q : List ι} {e f : ℝ}
lemma Sol.mono (u : G.Sol d p e) (k : e ≤ f) : G.Sol d p f := u.weaken (Perm.refl _) k
lemma Sol.reorder (u : G.Sol d p e) (k : Perm p q) : G.Sol d q e :=
  u.weaken k le_rfl
lemma solNil : G.Sol d [] 0 := by
  simpa using (Sol.route (G:=G) (d:=d) (p:=[]) (by simp))
lemma solOne (hd : demand d) (i : ι) : G.Sol d [i] (G.h i) := by
  simpa using (Sol.route (G:=G) (d:=d) (p:=[i]) (by simpa using (hd i).2))
lemma solDouble {v : ι} (load : d v+tot d p+tot d q ≤ 1) :
    G.Sol d (v::(p++q)) (G.walk v p+G.walk v q) := by
  have aux : Perm (p.reverse++v::q) (v::(p++q)) :=
    ((reverse_perm p).append_right _).trans perm_middle
  rw [← G.double]
  exact (Sol.route (by rw [tperm d aux,tcons,tapp]; linarith)).reorder aux
lemma solSkip {v : ι} (load : tot d p+tot d q ≤ 1) :
    G.Sol d (p++q) (G.walk v p+G.walk v q) := by
  have drop (a : ι) (l : List ι) :
      G.walk a (l++q) ≤ G.walk a (l++v::q) := by
    induction l generalizing a with
    | nil => exact G.reach a v q
    | cons i l ih => simp only [cons_append,walk]; exact add_le_add_left (ih i) _
  have aux := (reverse_perm p).append_right q
  rw [← G.double]
  exact (Sol.route (p:=p.reverse++q) (by rw [tperm d aux,tapp]; exact load)).weaken aux
    (drop G.o p.reverse)
lemma solSeparate (v : ι) (lp : tot d p ≤ 1) (lq : tot d q ≤ 1) :
    G.Sol d (p++q) (G.walk v p+G.walk v q+G.h v) := by
  apply ((Sol.route lp).pair (Sol.route lq)).mono
  unfold cost h
  linarith [G.reach G.o v p,G.reach G.o v q]
end Space
end UC
