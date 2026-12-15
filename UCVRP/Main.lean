import UCVRP.Ledger
noncomputable section
namespace UC.Space
open List
set_option maxHeartbeats 1500000
variable {ι : Type*} {G : Space ι} {d : ι → ℝ} {p : List ι} {C W T M : ℝ}
lemma combinePrices (G : Space ι) (d : ι → ℝ) (p : List ι) :
    tot (fun i => P (d i)*G.h i) p =
      b*tot (G.charge d a) p + g*tot (G.charge d b) p := by
  induction p with
  | nil => simp
  | cons x l ih =>
    rw [tcons,tcons,tcons,ih]
    unfold charge P N
    ring
lemma radial (G : Space ι) (p : List ι) (i : ι) (h : i ∈ p) :
    G.h i ≤ G.cost p := by
  rw [← G.alone]
  exact G.shortcut G.o (singleton_sublist.mpr h)
lemma localBound (hd : demand d) (hp : p.Nodup) (load : tot d p ≤ 1)
    (w : top G.h p W) (t : top (G.reward d b) p T) (m : G.maxSaving d a p M) :
    b*(tot (G.charge d a) p-W-M) + g*(tot (G.charge d b) p-T) ≤ s*G.cost p := by
  classical
  obtain ⟨i,hi,wi⟩ := w.1
  have he : g*W ≤ g*T := by
    apply mul_le_mul_of_nonneg_left _ gp.le
    have f := t.2 i hi
    unfold reward at f
    linarith [G.rewardPos hd bh.le bp.le i]
  have hm : 0 ≤ M := m.2 0 (Or.inl rfl)
  have rad (j) (hj : j ∈ p.toFinset) : 0 ≤ G.h j ∧ G.h j ≤ W :=
    ⟨mul_nonneg (by norm_num) (G.nn ..),w.2 j (mem_toFinset.mp hj)⟩
  have ma (j) (hj : j ∈ p.toFinset) : mark (d j)*G.h j ≤ g*T := by
    rw [markEq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (t.2 j (mem_toFinset.mp hj)) gp.le
  have pa (j) (hj : j ∈ p.toFinset) (k) (hk : k ∈ p.toFinset) (e : j ≠ k) :
      N (d j)*G.h j + N (d k)*G.h k ≤ b*M+b*G.cost p := by
    have h := m.2 _ (Or.inr ⟨j,mem_toFinset.mp hj,k,mem_toFinset.mp hk,e,rfl⟩)
    unfold N
    unfold charge at h
    linarith [mul_le_mul_of_nonneg_left h bp.le]
  have q := proposition6 p.toFinset d G.h (G.cost p) W (g*T) (b*M)
    (fun j _ => hd j) (by rw [sum_toFinset _ hp]; exact load)
    rad (by rw [wi]; exact (rad i (mem_toFinset.mpr hi)).1)
    (wi.le.trans (G.radial p i hi)) he ma (mul_nonneg bp.le hm) pa
  rw [sum_toFinset _ hp] at q
  have q1 := G.combinePrices d p
  unfold tot at *
  linarith

lemma Ledger.bound (h : G.Ledger d a b p C W T M) (hd : demand d) (hp : p.Nodup) :
    b*(tot (G.charge d a) p-W-M)+g*(tot (G.charge d b) p-T) ≤ s*C := by
  induction h with
  | nil => simp
  | route l w t m => exact localBound hd hp l w t m
  | join _ _ i j =>
    obtain ⟨h1,h2,_⟩ := nodup_append.mp hp
    rw [tapp,tapp]
    linarith [i h1,j h2]
  | order _ e ih =>
    rw [← tperm _ e,← tperm _ e]
    exact ih (e.nodup_iff.mpr hp)

/-- For every optimal choice of bases and matching, its upper budget
is attainable and is bounded by rho times any feasible comparison cost. -/
theorem runBound [Finite ι] (hd : demand d) (hp : p.Nodup) {out : ℝ}
    (run : G.Run d a b p out) :
    G.Sol d p out ∧ ∀ C, G.Sol d p C → out ≤ rho*C := by
  refine ⟨run.feasible hd hp ap.le (ab.le.trans bh.le) bp.le bh.le,?_⟩
  intro C opt
  obtain ⟨R,w,t,m,h,rc⟩ := opt.account a b
  have f := lemma5 hd run h b bp.le (by linarith [bh])
  have k := h.bound hd hp
  change out ≤ 2*R+b*(_-_-_)+g*(_-_) at f
  rw [← two]
  linarith only [f,k,rc,mul_le_mul_of_nonneg_left rc sp.le]

/-- Theorem 1, approximation guarantee. The output bound is fixed without
access to the comparator. Neither optimality oracle is a hypothesis. -/
theorem theorem1 [Finite ι] (G : Space ι) (d : ι → ℝ) (p : List ι)
    (hd : demand d) (hp : p.Nodup) :
    ∃ out, G.Run d a b p out ∧ G.Sol d p out ∧
     ∀ C, G.Sol d p C → out ≤ ((51-Real.sqrt 1353)/6)*C := by
  obtain ⟨out,e⟩ := G.runExists d a b p
  exact ⟨out,e,runBound hd hp e⟩
end UC.Space
