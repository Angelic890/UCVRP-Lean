import UCVRP.Walk
import UCVRP.Tiles
noncomputable section
namespace UC.Space
open List
variable {ι : Type*} {G : Space ι} {d : ι → ℝ}
def Arm (G : Space ι) (d : ι → ℝ) (v : ι) (l : List ι) (x e : ℝ) :=
  ∃ p q K, Perm l (p++q) ∧ tot d p ≤ x ∧ G.Sol d q K ∧ G.walk v p+K ≤ G.walk v l+e
noncomputable def charge (G : Space ι) (d : ι → ℝ) (u : ℝ) (i : ι) := price u (d i)*G.h i
variable {i : ι} {l : List ι} {x e : ℝ}
lemma Arm.take (v : ι) (w : G.Arm d i l x e) :
    G.Arm d v (i::l) (x+d i) (e+0) := by
  obtain ⟨p,q,K,h,t,o,f⟩ := w
  exact ⟨i::p,q,K,h.cons i,by rw [tcons]; linarith,o,by rw [walk,walk]; linarith⟩
lemma Arm.large (v : ι) (hd : demand d) (w : G.Arm d i l x e) :
    G.Arm d v (i::l) (x+0) (e+G.h i) := by
  obtain ⟨p,q,K,h,t,o,f⟩ := w
  refine ⟨p,[i]++q,_,(h.cons i).trans perm_middle.symm,by linarith,
    (solOne hd i).pair o,?_⟩
  rw [walk]
  linarith [G.reach v i p]
lemma Arm.move (v : ι) (w : G.Arm d i l x e) (hp : d i+x ≤ 1)
    {X : ℝ} (hl : 0 ≤ X) : G.Arm d v (i::l) X (e+G.h i) := by
  obtain ⟨p,q,K,h,t,o,f⟩ := w
  have sol : G.Sol d (i::p) (G.cost (i::p)) := Sol.route (by rw [tcons]; linarith)
  refine ⟨[],(i::p)++q,_,h.cons i,by simpa using hl,sol.pair o,?_⟩
  simp only [walk,cost,Space.h]
  linarith [G.tri v i G.o,G.sym G.o i]
lemma Arm.separate (v : ι) (hd : demand d) (w : G.Arm d i l x e) (hp : x ≤ 1)
    {X : ℝ} (hl : 0 ≤ X) : G.Arm d v (i::l) X (e+2*G.h i) := by
  obtain ⟨p,q,K,h,t,o,f⟩ := w
  have sol : G.Sol d p (G.cost p) := Sol.route (t.trans hp)
  refine ⟨[],[i]++(p++q),_,h.cons i,by simpa using hl,
    (solOne hd i).pair (sol.pair o),?_⟩
  simp only [walk,cost,Space.h]
  linarith [G.tri v i G.o,G.sym G.o i,G.reach G.o i p]

set_option maxHeartbeats 1200000
lemma armTile (G : Space ι) (hd : demand d) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2)
    (v : ι) (L : List ι) :
    Tile (G.Arm d v L) 0 (1-u) ((1-u)*tot (G.charge d u) L) := by
  let t := 1-u
  have tp : 0 < t := by unfold t; linarith
  have tu : t ≤ 1 := by unfold t; linarith
  induction L generalizing v with
  | nil =>
    rw [tnil,mul_zero]
    have w : Tile (G.Arm d v []) 0 t (0*(t-0)) :=
      Tile.flat tp.le (fun _ h _ => ⟨[],[],0,Perm.refl _,by simpa using h.le,solNil,le_rfl⟩)
    simpa using w
  | cons i l ih =>
    let c := G.h i
    have nn := (hd i).1
    let Q := G.Arm d v (i::l)
    have H : Tile (G.Arm d i l) 0 t (t*tot (G.charge d u) l) := ih i
    rw [tcons]
    by_cases dl : d i ≤ 1/2
    · let a := min (d i) u
      have al : 0 ≤ a := le_min nn hu
      have ar : a ≤ d i := min_le_left ..
      have dt : d i ≤ t := by unfold t; linarith
      obtain ⟨A,B,low,high,q⟩ := H.cut (sub_nonneg.mpr dt) (show t-d i ≤ t by linarith)
      obtain ⟨C,D,first,second,eq⟩ := high.cut (show t-d i ≤ t-d i+a by linarith) (by linarith)
      have low' : Tile Q (d i) t A := by
        have w := low.shift (Q:=Q) (d i) 0 (fun _ _ _ _ W => W.take v)
        simpa using w
      have first' : Tile Q 0 a (C+c*a) := by
        have w := first.shift (Q:=Q) (d i-t) c (fun x _ h k W =>
          W.move v (by have au : a ≤ u := min_le_right ..; unfold t at *; linarith) (by linarith))
        convert w using 1 <;> ring
      have second' : Tile Q a (d i) (D+2*c*(d i-a)) := by
        have w := second.shift (Q:=Q) (d i-t) (2*c) (fun x _ h k W =>
          W.separate v hd (by linarith) (by linarith))
        convert w using 1 <;> ring
      have id : d i-a = max (d i-u) 0 := by
        unfold a
        rcases le_total (d i) u with h|h
        · rw [min_eq_left h,max_eq_right (by linarith)]; ring
        rw [min_eq_right h,max_eq_left (by linarith)]
      have chargeEq : t*G.charge d u i = (d i+(d i-a))*c := by
        unfold t charge c
        rw [← mul_assoc,pform hu' dl,id]
      change Tile Q 0 t (t*_)
      rw [show t*(G.charge d u i + tot (G.charge d u) l) =
          C+c*a+(D+2*c*(d i-a))+A by linarith]
      exact (first'.glue second').glue low'
    · have q := H.shift (Q:=Q) 0 c (fun _ _ _ _ W => W.large v hd)
      change Tile Q 0 t (t*_)
      have ci : G.charge d u i = c := by unfold charge c; rw [psat hu' (by linarith),one_mul]
      rw [ci, mul_add,mul_comm t c,add_comm]
      simpa only [zero_add,add_zero,sub_zero] using q
end UC.Space
