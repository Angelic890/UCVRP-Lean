import UCVRP.Prices
noncomputable section
namespace UC
set_option maxHeartbeats 1400000
def adm (x r z : ℝ) := 0 ≤ x ∧ x ≤ 1/2 ∧ 0 ≤ r ∧ r ≤ 1 ∧ (g+min x b)*r ≤ g+z
lemma sm {x r z : ℝ} (h : adm x r z) (l : x ≤ a) : E x r ≤ 0 := by
  have f : P x = (1+s)*x := by
    rw [pf h.2.1,nf h.2.1,max_eq_right (sub_nonpos.2 l),
      max_eq_right (sub_nonpos.2 (l.trans ab.le))]
    ring
  unfold E
  rw [f]
  exact sub_nonpos.2 (mul_le_of_le_one_right (mul_nonneg (by linarith [sp]) h.1) h.2.2.2.1)
lemma med {x r z : ℝ} (h : adm x r z) (l : a < x) (u : x ≤ b) :
    N x = s*(2*x-a) ∧ P x = x + s*(2*x-a) ∧ x-z ≤ (g+x)*(1-r) := by
  have k := h.2.2.2.2
  rw [min_eq_left u] at k
  rw [pf h.2.1,nf h.2.1,max_eq_right (sub_nonpos.2 u),max_eq_left (sub_nonneg.2 l.le)]
  constructor
  · ring
  constructor
  · ring
  linarith
lemma med0 {x r z : ℝ} (h : adm x r z) (l : a < x) (u : x ≤ b) :
    E x r ≤ s*(x-a) := by
  have f := (med h l u).2.1
  have p : 0 ≤ P x := by rw [f]; exact add_nonneg h.1 (mul_nonneg sp.le (by linarith [ap]))
  unfold E
  linarith [mul_le_of_le_one_right p h.2.2.2.1, f]
lemma noBig {x r z : ℝ} (h : adm x r z) (u : x ≤ b) (hz : 0 ≤ z) :
    E x r ≤ z*x := by
  by_cases l : x ≤ a
  · exact (sm h l).trans (mul_nonneg hz h.1)
  have ha := lt_of_not_ge l
  obtain ⟨_, f, k⟩ := med h ha u
  have q : (g+x)*x ≤ P x := by
    have e : g+x ≤ 1 := by unfold g; linarith
    nlinarith [mul_nonneg sp.le (show 0 ≤ 2*x-a by linarith [ap]), h.1]
  have m : s*(x-a) ≤ x*x := by
    have d : x-a ≥ 0 := by linarith
    nlinarith [sq_nonneg (x-2*a),mul_nonneg (show 0 ≤ 4*a-s by linarith [ss.2,aa.1]) d]
  unfold E
  linarith [mul_le_mul_of_nonneg_right k h.1,
    mul_le_mul_of_nonneg_right q (sub_nonneg.2 h.2.2.2.1)]
lemma medPair {x r z : ℝ} (h : adm x r z) (l : a < x) (u : x ≤ b) :
    2*E x r - N x*r ≤ -b*(b-z) ∧
    3*E x r - N x*r ≤ -b*(b-z)+(s-b)*(x-1/6) ∧
    3*E x r - N x*r ≤ -b*(b-z)+(s-b)*(x-1/6)-(x-z)/4 := by
  obtain ⟨n,f,k⟩ := med h l u
  have y : 0 ≤ N x := by rw [n]; exact mul_nonneg sp.le (by linarith [ap])
  have j : P x = x + N x := by rw [f,n]
  have e1 : b*(g+x) ≤ 2*P x - N x := by
    have z1 : 0.14*0.368 ≤ N x := by rw [n,mul_comm s]; exact mul_le_mul (by linarith [aa.1]) ss.1.le (by norm_num) (by linarith [aa.1])
    have z2 : g+x ≤ 1 := by unfold g; linarith
    linarith [bb.2,aa.1,mul_le_of_le_one_right bp.le z2]
  have e2 : (b+1/4)*(g+x) ≤ 3*P x-N x := by
    have z1 : 0.368*x ≤ N x := by rw [n]; nlinarith [h.1,ss.1,sp]
    have e : g+x ≤ 1 := by unfold g; linarith
    have gg : g < 0.685 := by unfold g; linarith [bb.1]
    nlinarith [aa.1,bb.2,gp,h.1]
  have nr := sub_nonneg.2 h.2.2.2.1
  unfold E
  constructor
  · rw [f,n]
    rw [f,n] at e1
    linarith [mul_le_mul_of_nonneg_left k bp.le,
      mul_le_mul_of_nonneg_right e1 nr,crit2,mul_le_mul_of_nonneg_left l.le bp.le]
  rw [f,n]
  rw [f,n] at e2
  have g1 : 0 ≤ g+x := add_nonneg gp.le h.1
  constructor
  · linarith [mul_le_mul_of_nonneg_left k bp.le,crit,
      mul_le_mul_of_nonneg_right (show b*(g+x) ≤ 3*(x+s*(2*x-a))-s*(2*x-a) by linarith) nr]
  · linarith [mul_le_mul_of_nonneg_left k (show 0 ≤ b+1/4 by linarith [bp]),crit,
      mul_le_mul_of_nonneg_right e2 nr]
lemma big {x r z : ℝ} (h : adm x r z) (l : b < x) (_hz : 0 ≤ z) :
    E x r - N x*r ≤ 2*z*x-b*(g+z) ∧
    E x r ≤ z - (1+s)*(s+2*z)*(1/2-x) := by
  have t : r ≤ g+z := by
    have hh := h.2.2.2.2
    rw [min_eq_right l.le,show g+b=1 by unfold g; ring,one_mul] at hh
    exact hh
  have n : N x = s*(2*x-a) := by
    rw [nf h.2.1,max_eq_left (sub_nonneg.2 (ab.trans l).le)]; ring
  have f : P x = N x + (2*x-b) := by
    rw [pf h.2.1,max_eq_left (sub_nonneg.2 l.le)]; ring
  have y := mul_le_mul_of_nonneg_left t (show 0 ≤ 2*x-b by linarith [bp])
  unfold E
  rw [f]
  constructor
  · linarith [congrArg (fun e : ℝ => e*x) gbs]
  · have en : N x = b-2*s*(1/2-x) := by linarith [sa]
    have pn : 0 ≤ N x := by rw [n]; exact mul_nonneg sp.le (by linarith [ab,bp])
    have yn := mul_le_mul_of_nonneg_left t pn
    rw [en] at yn ⊢
    unfold g at *
    unfold s at *
    linarith
end UC
