import Kinematics

/-! Consequences: the cutoff of the paper fails, and a corrected domain. -/

namespace NPiPi

/-- Pion spectator: `f < (M+m)²` is the quadratic inequality whose positive root is `σ*`. -/
theorem f_lt_iff_pion {E M m s : ℝ} (hE : 0 < E) (hs : 0 < s) :
    f E m M m s < (M+m)^2 ↔
      (E^2-m^2)*(E^2*M^2-m^4) < (E^2-m^2)*s^2 + (m*(2*M-m)*E^2+2*m^4)*s := by
  have : (M+m)^2 - f E m M m s =
      ((E^2-m^2)*s^2 + (m*(2*M-m)*E^2+2*m^4)*s - (E^2-m^2)*(E^2*M^2-m^4))/(E^2*s) := by
    simp only [f]; field_simp; ring
  rw [← sub_pos, this, div_pos_iff_of_pos_right (by positivity), sub_pos]

/-- Nucleon spectator (a pion pair): same, with positive root `τ*`. -/
theorem f_lt_iff_nucleon {E M m s : ℝ} (hE : 0 < E) (hs : 0 < s) :
    f E M m m s < (M+m)^2 ↔
      m^2*(E^2-M^2)^2 < (E^2-m^2)*s^2 + (E^2*(2*M*m+m^2)-2*m^2*(E^2-M^2))*s := by
  have : (M+m)^2 - f E M m m s =
      ((E^2-m^2)*s^2 + (E^2*(2*M*m+m^2)-2*m^2*(E^2-M^2))*s - m^2*(E^2-M^2)^2)/(E^2*s) := by
    simp only [f]; field_simp; ring
  rw [← sub_pos, this, div_pos_iff_of_pos_right (by positivity), sub_pos]

/-- The condition `f ≤ (M+m)²` implies `Re (P-r)² < (M+2m)²`, the constraint found in the paper. -/
theorem one_pion_constraint {E ms μ M m s : ℝ} {r : Fin 4 → ℂ} (hm : 0 < m) (hM : 0 < M) (hE : 0 < E)
    (hE3 : E < M+3*m) (H : IsSubPion E ms μ m s r) (hf : f E ms μ m s ≤ (M+m)^2) :
    (minkC (fun i => (tot E i : ℂ) - r i) (fun i => (tot E i : ℂ) - r i)).re < (M+2*m)^2 := by
  obtain ⟨e, κ, U, b, a1, a2, a3, a4, a5, a6, a7, a8⟩ := H.shape hE
  have hv : (minkC (fun i => (tot E i : ℂ) - r i) (fun i => (tot E i : ℂ) - r i)).re
      = E^2-2*E*(e*U 0)+m^2 := by
    simp only [minkC, a7, tot]; simp only [mink] at *
    simp [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im]
    linear_combination e^2*a4 - a6 + a2
  have n1 : 1 ≤ (U 0)^2 := by simp only [mink] at a4; nlinarith [sq_nonneg (U 1), sq_nonneg (U 2), sq_nonneg (U 3)]
  rw [hv]; nlinarith [mul_le_mul_of_nonneg_left n1 (sq_nonneg m)]

/-- **Main result.** `M_N = 1`, `M_π = 1/5`. For every `1.255 ≤ E < 1.6` there are on-shell initial and final
states, with both pion-spectator pairs strictly inside the region kept by the cutoff and below the N pi
threshold, at which `W²` equals the N pi threshold `(M_N+M_π)²`. -/
theorem cutoff_fails {E : ℝ} (h1 : 1.255 ≤ E) (h2 : E < 1.6) :
    ∃ s r r', sigmaMin E < s ∧ s < (1+1/5)^2 ∧ IsSubPion E (1/5) 1 (1/5) s r ∧
      IsSubPion E (1/5) 1 (1/5) s r' ∧ Wsq E r r' = (((1+1/5)^2 : ℝ) : ℂ) := by
  have hE : 0 < E := by linarith
  have x0 : 0 ≤ E-251/200 := by linarith
  have y0 : 0 < 8/5-E := by linarith
  let q : ℝ → ℝ := fun s => (E^2-(1/5)^2)*s^2 + ((1/5)*(2*1-1/5)*E^2+2*(1/5)^4)*s - (E^2-(1/5)^2)*(E^2*1^2-(1/5)^4)
  have hsm : 1 ≤ sigmaMin E := by unfold sigmaMin; nlinarith [sq_nonneg ((E-1.24)/0.36)]
  have hlo : q (sigmaMin E) < 0 := by
    have e : -q (sigmaMin E) = (18172844258879/67448851925625)*((E-251/200)^0*(8/5-E)^6) + (49500645563318944/67448851925625)*((E-251/200)^1*(8/5-E)^5) + (77888597171384128/22482950641875)*((E-251/200)^2*(8/5-E)^4) + (139877845408181248/22482950641875)*((E-251/200)^3*(8/5-E)^3) + (341912347155595264/67448851925625)*((E-251/200)^4*(8/5-E)^2) + (7249995014078464/4496590128375)*((E-251/200)^5*(8/5-E)^1) + (73023386288128/2697954077025)*((E-251/200)^6*(8/5-E)^0) := by
      simp only [q, sigmaMin]; ring
    have : 0 < -q (sigmaMin E) := by rw [e]; positivity
    linarith
  have hsm2 : sigmaMin E < 1.44 := by
    have : ((E-1.24)/0.36)^2 < 1 := by rw [sq_lt_one_iff₀ (by apply div_nonneg <;> linarith), div_lt_one (by norm_num)]; linarith
    unfold sigmaMin; linarith
  have hhi : 0 < q 1.44 := by simp only [q]; nlinarith [mul_nonneg (show 0 ≤ E^2-1.57 by nlinarith) (show 0 ≤ 2.56-E^2 by nlinarith)]
  have hc : ContinuousOn q (Set.Icc (sigmaMin E) 1.44) := by fun_prop
  obtain ⟨s, ⟨s1, s2⟩, hs⟩ := intermediate_value_Ioo hsm2.le hc ⟨hlo, hhi⟩
  have hs0 : 0 < s := by linarith
  have hfs : f E (1/5) 1 (1/5) s = (1+1/5)^2 := by
    have : (1+1/5:ℝ)^2 - f E (1/5) 1 (1/5) s = q s/(E^2*s) := by simp only [f, q]; field_simp; ring
    rw [hs] at this; simp at this; linarith
  -- s ≤ (E - 1/5)²
  have hsE : s ≤ (E-1/5)^2 := by
    by_contra hcon
    rw [not_le] at hcon
    have : 0 < q ((E-1/5)^2) := by
      have e : q ((E-1/5)^2) = (7746366139241/107918163081)*((E-251/200)^0*(8/5-E)^6) + (50276609095520/35972721027)*((E-251/200)^1*(8/5-E)^5) + (85059481825600/11990907009)*((E-251/200)^2*(8/5-E)^4) + (1773368740480000/107918163081)*((E-251/200)^3*(8/5-E)^3) + (711822417920000/35972721027)*((E-251/200)^4*(8/5-E)^2) + (145267097600000/11990907009)*((E-251/200)^5*(8/5-E)^1) + (322961408000000/107918163081)*((E-251/200)^6*(8/5-E)^0) := by
        simp only [q]; ring
      rw [e]; positivity
    have : q ((E-1/5)^2) < q s := by
      have e : q s - q ((E-1/5)^2) = (s-(E-1/5)^2)*((E^2-(1/5)^2)*(s+(E-1/5)^2)+((1/5)*(2*1-1/5)*E^2+2*(1/5)^4)) := by
        simp only [q]; ring
      have g : 0 < E^2-(1/5)^2 := by nlinarith
      have : 0 < q s - q ((E-1/5)^2) := by rw [e]; apply mul_pos (by linarith); positivity
      linarith
    linarith
  obtain ⟨r, r', a, b, c⟩ := attained (E := E) (ms := 1/5) (μ := 1) (m := 1/5) (s := s) hE (by norm_num) hs0 hsE
    (by linarith) (by
      have : ((s+(1/5)^2-1^2)/(2*s))^2*s = (s+(1/5)^2-1^2)^2/(4*s) := by field_simp; ring
      rw [this, div_le_iff₀ (by positivity)]; nlinarith)
  exact ⟨s, r, r', s1, by norm_num at s2 ⊢; exact s2, a, b, by rw [c, hfs]⟩

/-- **Corrected domain.** If every subthreshold pair satisfies the quadratic inequality of `f_lt_iff_pion` or
`f_lt_iff_nucleon`, i.e. `f < (M+m)²`, then `Re W²` stays below the N pi threshold. -/
theorem corrected_sub {E ms μ s ms' μ' s' M m : ℝ} {r r' : Fin 4 → ℂ} (hE : 0 < E)
    (H : IsSubPion E ms μ m s r) (H' : IsSubPion E ms' μ' m s' r')
    (h : f E ms μ m s < (M+m)^2) (h' : f E ms' μ' m s' < (M+m)^2) :
    (Wsq E r r').re < (M+m)^2 := by have := re_Wsq_le hE H H'; linarith

/-- Same with one real pion, which has `m ≤ p 0` and `p 0 < E - M` in a three-body state. -/
theorem corrected_real {E ms μ s M m : ℝ} {r r' : Fin 4 → ℂ} {p : Fin 4 → ℝ} (hm : 0 < m) (hmM : m < M)
    (hE : M < E) (hE3 : E < M+3*m) (H : IsSubPion E ms μ m s r) (H' : IsRealPion m r' p) (hp : p 0 < E-M)
    (h : f E ms μ m s < (M+m)^2) : (Wsq E r r').re < (M+m)^2 := by
  have h0 := re_Wsq_le_real (by linarith) hm H H'
  obtain ⟨-, p0, hp2⟩ := H'
  have : m ≤ p 0 := by
    apply le_of_sq_le_sq _ p0.le; simp only [mink] at hp2; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  have : (E-2*p 0)^2 < (M+m)^2 := by apply sq_lt_sq' <;> linarith
  linarith

end NPiPi

#print axioms NPiPi.cutoff_fails
#print axioms NPiPi.corrected_sub
#print axioms NPiPi.corrected_real
#print axioms NPiPi.one_pion_constraint
