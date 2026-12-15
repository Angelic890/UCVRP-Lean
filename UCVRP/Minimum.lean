import UCVRP.Forest
import Mathlib.Data.Finset.Max
noncomputable section
namespace UC
open List Set

def sums (F : Set ℝ) : ℕ → Set ℝ
| 0 => {0}
| n+1 => (fun z : ℝ × ℝ => z.1+z.2) '' (F ×ˢ sums F n)
variable {F : Set ℝ}
lemma sumsFinite (h : F.Finite) (n : ℕ) : (sums F n).Finite := by
  induction n with
  | zero => exact finite_singleton _
  | succ n ih => exact (h.prod ih).image _
lemma digit {e : ℝ} (h : e ∈ F) : e ∈ sums F 1 :=
  ⟨(e,0),⟨h,rfl⟩,add_zero _⟩
lemma cat {n m : ℕ} {e f : ℝ} (h : e ∈ sums F n) (k : f ∈ sums F m) :
    e+f ∈ sums F (n+m) := by
  induction n generalizing e with
  | zero =>
    have : e=0 := h
    simpa [this] using k
  | succ n ih =>
    obtain ⟨⟨x,y⟩,⟨a,b⟩,rfl⟩ := h
    rw [Nat.succ_add]
    exact ⟨(x,y+f),⟨a,ih b⟩,(add_assoc ..).symm⟩

lemma best {S : Set ℝ} (h : S.Finite) (w : S.Nonempty) (f : ℝ → ℝ) :
    ∃ x ∈ S, ∀ y ∈ S, f x ≤ f y := by
  classical
  obtain ⟨j,hj,hk⟩ := Finset.exists_min_image h.toFinset f
    (by obtain ⟨i,hi⟩ := w; exact ⟨i,by simpa⟩)
  exact ⟨j,by simpa using hj,fun k h => hk k (by simpa)⟩

namespace Space
variable {ι : Type*} (G : Space ι) (L : ι → ℝ)
def coins := range (fun q : ι × ι => 2*G.c q.1 q.2) ∪ range (fun i => -L i)
lemma token (i j : ι) : 2*G.c i j ∈ sums (G.coins L) 1 :=
  digit (Or.inl ⟨(i,j),rfl⟩)
lemma pathTokens (i : ι) (p : List ι) :
    2*G.walk i p ∈ sums (G.coins L) (p.length+1) := by
  induction p generalizing i with
  | nil => exact G.token L i G.o
  | cons j p ih =>
    rw [walk,mul_add,length_cons,Nat.add_comm (p.length+1) 1]
    exact cat (G.token L i j) (ih j)
variable {G L} {I J : List ι} {D : ℝ}
lemma Wing.tokens (L : ι → ℝ) {v : ι} (h : G.Wing v I D) :
    2*D ∈ sums (G.coins L) (I.length+1) := by
  induction h with
  | path l => exact G.pathTokens L v l
  | @leaf l p q x y W w eq ih =>
    have he := congrArg List.length eq
    simp only [length_cons,length_append] at he
    rw [mul_add,length_tail,length_append,length_cons,length_cons]
    convert cat ih (G.token L x y) using 2
    omega
lemma zeros (G : Space ι) (L : ι → ℝ) (n : ℕ) : (0:ℝ) ∈ sums (G.coins L) n := by
  induction n with
  | zero => exact rfl
  | succ n ih => simpa [G.refl] using cat ih (G.token L G.o G.o)
lemma Basis.tokens (h : G.Basis L I J D) :
    D ∈ sums (G.coins L) (2*I.length+J.length) := by
  induction h with
  | empty => exact rfl
  | @block v l r i j p q X Y x y _ _ k m =>
    have w : -L v ∈ sums (G.coins L) 1 := digit (Or.inr ⟨v,rfl⟩)
    rw [mul_add,sub_eq_add_neg]
    have l1 := k.length_eq
    have l2 := m.length_eq
    simp only [length_append] at l1 l2
    simp only [length_cons,length_append]
    have eq := cat (cat (cat (x.tokens L) (y.tokens L)) w) (G.zeros L (i.length+j.length))
    rw [add_zero] at eq
    convert eq using 2
    omega
  | join _ _ a b =>
    simp only [length_append]
    convert cat a b using 2
    omega
  | order _ p q h => rw [← p.length_eq,← q.length_eq]; exact h
lemma stars (G : Space ι) (L : ι → ℝ) (I : List ι) : ∃ w, G.Basis L I I w := by
  induction I with
  | nil => exact ⟨0,.empty⟩
  | cons i l ih =>
    obtain ⟨w,q⟩ := ih
    exact ⟨_,(G.bid L [i] i (by simp)).join q⟩

def Cheapest (G : Space ι) (L : ι → ℝ) (I : List ι) (w : ℝ) :=
  G.Basis L I I w ∧ ∀ c, G.Basis L I I c → w ≤ c
theorem minimumBasis [Finite ι] (G : Space ι) (L : ι → ℝ) (I : List ι) :
    ∃ w, G.Cheapest L I w := by
  have f : (G.coins L).Finite := (finite_range _).union (finite_range _)
  have fs : {w | G.Basis L I I w}.Finite :=
    (sumsFinite f (2*I.length+I.length)).subset fun _ w => Basis.tokens w
  exact best fs (G.stars L I) id

/-- A reference family, with one freely chosen marker per route.
The index is its sum of twice the tour cost less its marker reward. -/
inductive Ref (G : Space ι) (L : ι → ℝ) : List ι → ℝ → Prop
| nil : Ref G L [] 0
| tour (p : List ι) (i : ι) : i ∈ p → Ref G L p (2*G.cost p-L i)
| join {p q : List ι} {A B : ℝ} : Ref G L p A → Ref G L q B → Ref G L (p++q) (A+B)
| order {p q : List ι} {A : ℝ} : Ref G L p A → Perm p q → Ref G L q A
lemma Ref.bid (w : G.Ref L I D) : G.Basis L I I D := by
  induction w with
  | nil => exact .empty
  | tour p i h => exact G.bid L p i h
  | join _ _ a b => exact a.join b
  | order _ p a => exact a.order p p

/-- Lemma 3 in paired-component coordinates. -/
theorem lemma3 [Finite ι] (G : Space ι) (L : ι → ℝ) (I : List ι) :
    ∃ W C, G.Cheapest L I W ∧ G.Marked L I C ∧ C ≤ W ∧
           ∀ R, G.Ref L I R → W ≤ R := by
  obtain ⟨W,h⟩ := G.minimumBasis L I
  obtain ⟨C,t,k⟩ := h.1.extract
  exact ⟨W,C,h,t,k,fun _ r => h.2 _ r.bid⟩
end Space
end UC
