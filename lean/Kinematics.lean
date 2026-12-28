import Mathlib

/-! Kinematics of the N pi normal threshold in W² = (P - r - r')² for N pi pi → N pi pi.
All statements are in the overall rest frame, P = (E,0,0,0), metric (+,-,-,-). -/

namespace NPiPi

/-- Minkowski product on real and complex four-vectors (bilinear, no conjugation). -/
def mink (x y : Fin 4 → ℝ) : ℝ := x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3
def minkC (x y : Fin 4 → ℂ) : ℂ := x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

/-- Total momentum in the rest frame. -/
def tot (E : ℝ) : Fin 4 → ℝ := ![E, 0, 0, 0]

/-- `W² = (P - r - r')²`. -/
def Wsq (E : ℝ) (r r' : Fin 4 → ℂ) : ℂ :=
  minkC (fun i => (tot E i : ℂ) - r i - r' i) (fun i => (tot E i : ℂ) - r i - r' i)

/-- `r` is the momentum of a pion (mass `m`) in a pair with a companion of mass `μ`. The spectator has
mass `ms` and real on-shell momentum `k`; the pair has squared mass `s`; all particles are on shell, and
the relative momentum in the pair rest frame is imaginary (`b` real, orthogonal to the pair momentum). -/
def IsSubPion (E ms μ m s : ℝ) (r : Fin 4 → ℂ) : Prop :=
  ∃ k b : Fin 4 → ℝ, 0 < k 0 ∧ mink k k = ms ^ 2 ∧
    mink (fun i => tot E i - k i) (fun i => tot E i - k i) = s ∧ 0 < s ∧ 0 < E - k 0 ∧
    mink (fun i => tot E i - k i) b = 0 ∧
    (r = fun i => (((s + m ^ 2 - μ ^ 2) / (2 * s) * (tot E i - k i) : ℝ) : ℂ) + Complex.I * (b i : ℂ)) ∧
    minkC r r = (m : ℂ) ^ 2 ∧
    minkC (fun i => ((tot E i - k i : ℝ) : ℂ) - r i) (fun i => ((tot E i - k i : ℝ) : ℂ) - r i) = (μ : ℂ) ^ 2

/-- A pion with real on-shell momentum. -/
def IsRealPion (m : ℝ) (r : Fin 4 → ℂ) (p : Fin 4 → ℝ) : Prop :=
  (r = fun i => (p i : ℂ)) ∧ 0 < p 0 ∧ mink p p = m ^ 2

/-- Largest real part of `W²` for two pions from pairs of equal squared mass `s`. -/
noncomputable def f (E ms μ m s : ℝ) : ℝ :=
  E ^ 2 - 4 * E * ((s + m ^ 2 - μ ^ 2) / (2 * s)) * ((E ^ 2 + s - ms ^ 2) / (2 * E))
    + 4 * m ^ 2 * ((E ^ 2 + s - ms ^ 2) / (2 * E)) ^ 2 / s

/-- Cutoff of Hansen, Romero-López and Sharpe (eqs. B.7, B.8), M_N = 1, M_π = 1/5. -/
noncomputable def sigmaMin (E : ℝ) : ℝ :=
  1.04 ^ 2 + (1.192 ^ 2 - 1.04 ^ 2) * ((E - 1.24) / 0.36) ^ 2

/-! ### Core inequality: `r = e U + i b`, `U² = 1`, `b·U = 0`, `b² = -κ²`, `e² + κ² = m²` -/

lemma cs3 (a b c x y z A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h1 : a^2+b^2+c^2 ≤ A^2)
    (h2 : x^2+y^2+z^2 ≤ B^2) : a*x+b*y+c*z ≤ A*B := by
  apply le_of_sq_le_sq _ (mul_nonneg hA hB)
  have : (a*x+b*y+c*z)^2 ≤ (a^2+b^2+c^2)*(x^2+y^2+z^2) := by
    nlinarith [sq_nonneg (a*y-b*x), sq_nonneg (a*z-c*x), sq_nonneg (b*z-c*y)]
  calc _ ≤ _ := this
    _ ≤ A^2*B^2 := by gcongr
    _ = _ := by ring

lemma imag_bounds (U b : Fin 4 → ℝ) (κ : ℝ) (hU : mink U U = 1) (hb : mink U b = 0)
    (hk : mink b b = -κ^2) :
    (b 0)^2 ≤ κ^2 * ((U 0)^2-1) ∧ (b 1)^2+(b 2)^2+(b 3)^2 ≤ κ^2*(U 0)^2 := by
  simp only [mink] at *
  have h : (U 0 * b 0)^2 ≤ ((U 0)^2-1)*(κ^2+(b 0)^2) := by
    have e : U 0 * b 0 = U 1*b 1+U 2*b 2+U 3*b 3 := by linarith
    have e1 : (U 0)^2-1 = (U 1)^2+(U 2)^2+(U 3)^2 := by nlinarith
    have e2 : κ^2+(b 0)^2 = (b 1)^2+(b 2)^2+(b 3)^2 := by nlinarith
    rw [e, e1, e2]
    nlinarith [sq_nonneg (U 1*b 2-U 2*b 1), sq_nonneg (U 1*b 3-U 3*b 1), sq_nonneg (U 2*b 3-U 3*b 2)]
  constructor <;> nlinarith

lemma sqrt_part (U : Fin 4 → ℝ) (hU : mink U U = 1) :
    ∃ u, 0 ≤ u ∧ u^2 = (U 0)^2-1 ∧ (U 1)^2+(U 2)^2+(U 3)^2 = u^2 := by
  simp only [mink] at hU
  have : 0 ≤ (U 0)^2-1 := by nlinarith [sq_nonneg (U 1), sq_nonneg (U 2), sq_nonneg (U 3)]
  exact ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt this, by rw [Real.sq_sqrt this]; linarith⟩

lemma time_part (U U' : Fin 4 → ℝ) (u u' : ℝ) (hU0 : 0 < U 0) (hU0' : 0 < U' 0) (h0 : 0 ≤ u) (h0' : 0 ≤ u')
    (hu : u^2 = (U 0)^2-1) (hu' : u'^2 = (U' 0)^2-1)
    (hs : (U 1)^2+(U 2)^2+(U 3)^2 = u^2) (hs' : (U' 1)^2+(U' 2)^2+(U' 3)^2 = u'^2) :
    |mink U U'| ≤ U 0*U' 0+u*u' := by
  have a1 := cs3 (U 1) (U 2) (U 3) (U' 1) (U' 2) (U' 3) u u' h0 h0' hs.le hs'.le
  have a2 := cs3 (-U 1) (-U 2) (-U 3) (U' 1) (U' 2) (U' 3) u u' h0 h0' (by linarith) hs'.le
  have a3 : u*u' ≤ U 0*U' 0 :=
    mul_le_mul (le_of_sq_le_sq (by linarith) hU0.le) (le_of_sq_le_sq (by linarith) hU0'.le) h0' hU0.le
  have : 0 < U 0*U' 0 := mul_pos hU0 hU0'
  rw [abs_le]; constructor <;> simp only [mink] <;> linarith

lemma space_part (U U' b b' : Fin 4 → ℝ) (κ κ' u u' : ℝ) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hU0 : 0 < U 0)
    (hU0' : 0 < U' 0) (h0 : 0 ≤ u) (h0' : 0 ≤ u') (hu : u^2 = (U 0)^2-1) (hu' : u'^2 = (U' 0)^2-1)
    (hU : mink U U = 1) (hU' : mink U' U' = 1)
    (hb : mink U b = 0) (hb' : mink U' b' = 0) (hk : mink b b = -κ^2) (hk' : mink b' b' = -κ'^2) :
    -mink b b' ≤ κ*κ'*(U 0*U' 0+u*u') := by
  obtain ⟨p1, p2⟩ := imag_bounds U b κ hU hb hk
  obtain ⟨q1, q2⟩ := imag_bounds U' b' κ' hU' hb' hk'
  have a1 := cs3 (b 1) (b 2) (b 3) (b' 1) (b' 2) (b' 3) (κ*U 0) (κ'*U' 0) (by positivity) (by positivity)
    (by rw [mul_pow]; exact p2) (by rw [mul_pow]; exact q2)
  have a2 := cs3 (-b 0) 0 0 (b' 0) 0 0 (κ*u) (κ'*u') (by positivity) (by positivity)
    (by rw [mul_pow, hu]; linarith) (by rw [mul_pow, hu']; linarith)
  simp only [mink]; linarith

lemma core (E m e e' κ κ' : ℝ) (U U' b b' : Fin 4 → ℝ)
    (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (h : e^2+κ^2 = m^2) (h' : e'^2+κ'^2 = m^2)
    (hU0 : 0 < U 0) (hU0' : 0 < U' 0) (hU : mink U U = 1) (hU' : mink U' U' = 1)
    (hb : mink U b = 0) (hb' : mink U' b' = 0) (hk : mink b b = -κ^2) (hk' : mink b' b' = -κ'^2) :
    E^2 - 2*E*(e*U 0+e'*U' 0) + 2*m^2 + 2*(e*e'*mink U U' - mink b b') ≤
      ((E^2-4*E*(e*U 0)+4*m^2*(U 0)^2) + (E^2-4*E*(e'*U' 0)+4*m^2*(U' 0)^2))/2 := by
  obtain ⟨u, h0, hu, hs⟩ := sqrt_part U hU
  obtain ⟨u', h0', hu', hs'⟩ := sqrt_part U' hU'
  have hUU := time_part U U' u u' hU0 hU0' h0 h0' hu hu' hs hs'
  have hbb := space_part U U' b b' κ κ' u u' hκ hκ' hU0 hU0' h0 h0' hu hu' hU hU' hb hb' hk hk'
  have hC : 0 ≤ U 0*U' 0+u*u' := by positivity
  have hee : e*e'*mink U U' ≤ |e*e'| * (U 0*U' 0+u*u') := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hUU (abs_nonneg _)
  have hm : |e*e'| + κ*κ' ≤ m^2 := by
    have := two_mul_le_add_sq κ κ'
    have h3 : |e*e'| ≤ (e^2+e'^2)/2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (e-e'), sq_nonneg (e+e')]
    linarith
  have hC2 : U 0*U' 0+u*u' ≤ (U 0)^2+(U' 0)^2-1 := by
    linarith [sq_nonneg (U 0-U' 0), sq_nonneg (u-u'), two_mul_le_add_sq (U 0) (U' 0), two_mul_le_add_sq u u']
  have k1 : (|e*e'| + κ*κ')*(U 0*U' 0+u*u') ≤ m^2*((U 0)^2+(U' 0)^2-1) := mul_le_mul hm hC2 hC (sq_nonneg _)
  linarith

/-- A pion as `e U + i b`, together with the value `h` that bounds it. -/
def Shape (E m h : ℝ) (r : Fin 4 → ℂ) : Prop :=
  ∃ (e κ : ℝ) (U b : Fin 4 → ℝ), 0 ≤ κ ∧ e^2+κ^2 = m^2 ∧ 0 < U 0 ∧ mink U U = 1 ∧ mink U b = 0 ∧
    mink b b = -κ^2 ∧ (∀ i, r i = ((e*U i : ℝ) : ℂ) + Complex.I * (b i : ℂ)) ∧
    h = E^2-4*E*(e*U 0)+4*m^2*(U 0)^2

theorem Shape.bound {E m h h' : ℝ} {r r' : Fin 4 → ℂ} (H : Shape E m h r) (H' : Shape E m h' r') :
    (Wsq E r r').re ≤ (h+h')/2 := by
  obtain ⟨e, κ, U, b, a1, a2, a3, a4, a5, a6, a7, a8⟩ := H
  obtain ⟨e', κ', U', b', c1, c2, c3, c4, c5, c6, c7, c8⟩ := H'
  have := core E m e e' κ κ' U U' b b' a1 c1 a2 c2 a3 c3 a4 c4 a5 c5 a6 c6
  rw [a8, c8]
  refine le_trans (le_of_eq ?_) this
  simp only [Wsq, minkC, a7, c7, tot]
  simp only [mink] at *
  simp [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im]
  linear_combination e^2*a4 + e'^2*c4 - a6 - c6 + a2 + c2

lemma IsRealPion.shape {E m : ℝ} {r : Fin 4 → ℂ} {p : Fin 4 → ℝ} (hm : 0 < m) (H : IsRealPion m r p) :
    Shape E m ((E-2*p 0)^2) r := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨m, 0, fun i => p i/m, 0, le_rfl, by ring, by positivity, ?_, by simp [mink], by simp [mink], ?_, ?_⟩
  · simp only [mink] at *; field_simp; linarith
  · intro i; rw [h1]
    have : m * (p i/m) = p i := by field_simp
    simp only [this]; simp
  · field_simp; ring

lemma IsSubPion.shape {E ms μ m s : ℝ} {r : Fin 4 → ℂ} (hE : 0 < E) (H : IsSubPion E ms μ m s r) :
    Shape E m (f E ms μ m s) r := by
  obtain ⟨k, b, h1, h2, h3, hs, h4, h5, h6, h7, h8⟩ := H
  set t := (s+m^2-μ^2)/(2*s) with ht
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hq2 : Real.sqrt s^2 = s := Real.sq_sqrt hs.le
  have hQ0 : E-k 0 = (E^2+s-ms^2)/(2*E) := by
    simp [mink, tot] at h2 h3; field_simp; nlinarith
  have hre : t^2*s - mink b b = m^2 := by
    have := congrArg Complex.re h7
    rw [h6] at this
    simp [minkC, tot, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im, ← Complex.ofReal_pow] at this
    simp [mink, tot] at h3 ⊢
    linear_combination this - t^2*h3
  have hbneg : mink b b ≤ 0 := by
    simp [mink, tot] at h3 h5 ⊢
    have : (E-k 0)^2*(b 0)^2 ≤ ((E-k 0)^2-s)*(b 1^2+b 2^2+b 3^2) := by
      have e : (E-k 0)*b 0 = -(k 1*b 1+k 2*b 2+k 3*b 3) := by linarith
      have e1 : (E-k 0)^2-s = k 1^2+k 2^2+k 3^2 := by nlinarith
      rw [← mul_pow, e, e1]
      nlinarith [sq_nonneg (k 1*b 2-k 2*b 1), sq_nonneg (k 1*b 3-k 3*b 1), sq_nonneg (k 2*b 3-k 3*b 2)]
    have p : 0 < (E-k 0)^2 := by positivity
    have : (E-k 0)^2*(b 0^2-(b 1^2+b 2^2+b 3^2)) ≤ 0 := by nlinarith [sq_nonneg (b 1), sq_nonneg (b 2), sq_nonneg (b 3)]
    have := nonpos_of_mul_nonpos_right this p
    nlinarith
  refine ⟨t*Real.sqrt s, Real.sqrt (-mink b b), fun i => (tot E i-k i)/Real.sqrt s, b, Real.sqrt_nonneg _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt (by linarith), mul_pow, hq2]; linarith
  · simp [tot]; positivity
  · simp only [mink] at *; field_simp; rw [hq2]; linarith
  · simp only [mink] at *; field_simp; linarith
  · rw [Real.sq_sqrt (by linarith)]; ring
  · intro i; rw [h6]; have : t*Real.sqrt s*((tot E i-k i)/Real.sqrt s) = t*(tot E i-k i) := by field_simp
    simp only [this]
  · simp only [f, tot, Matrix.cons_val_zero]
    rw [← hQ0, ← ht, div_pow, hq2]; field_simp

/-! ### Results -/

/-- **Sharp bound.** Two pions from subthreshold pairs of any type. -/
theorem re_Wsq_le {E ms μ s ms' μ' s' m : ℝ} {r r' : Fin 4 → ℂ} (hE : 0 < E)
    (H : IsSubPion E ms μ m s r) (H' : IsSubPion E ms' μ' m s' r') :
    (Wsq E r r').re ≤ (f E ms μ m s + f E ms' μ' m s') / 2 := (H.shape hE).bound (H'.shape hE)

/-- One pion from a subthreshold pair and one with real momentum. -/
theorem re_Wsq_le_real {E ms μ s m : ℝ} {r r' : Fin 4 → ℂ} {p : Fin 4 → ℝ} (hE : 0 < E) (hm : 0 < m)
    (H : IsSubPion E ms μ m s r) (H' : IsRealPion m r' p) :
    (Wsq E r r').re ≤ (f E ms μ m s + (E - 2 * p 0) ^ 2) / 2 := (H.shape hE).bound (H'.shape hm)

/-- **The bound is attained** at `s = s'`, back-to-back spectators, whenever the pair is below threshold. -/
theorem attained {E ms μ m s : ℝ} (hE : 0 < E) (hms : 0 < ms) (hs : 0 < s) (hsE : s ≤ (E - ms) ^ 2)
    (hEm : ms < E) (hb : ((s + m ^ 2 - μ ^ 2) / (2 * s)) ^ 2 * s ≤ m ^ 2) :
    ∃ r r', IsSubPion E ms μ m s r ∧ IsSubPion E ms μ m s r' ∧ Wsq E r r' = (f E ms μ m s : ℂ) := by
  set t := (s+m^2-μ^2)/(2*s) with ht
  set Q := (E^2+s-ms^2)/(2*E) with hQ
  have hQs : s ≤ Q^2 := by
    have : Q^2 - s = ((E-ms)^2-s)*((E+ms)^2-s)/(4*E^2) := by rw [hQ]; field_simp; ring
    have h2 : 0 ≤ ((E-ms)^2-s)*((E+ms)^2-s)/(4*E^2) := by
      apply div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
    linarith
  have hQ0 : 0 < Q := by rw [hQ]; apply div_pos (by nlinarith) (by linarith)
  have hk0 : 0 < E-Q := by
    have : E-Q = (E^2+ms^2-s)/(2*E) := by rw [hQ]; field_simp; ring
    rw [this]; apply div_pos (by nlinarith) (by linarith)
  have hkk : (E-Q)^2-(Q^2-s) = ms^2 := by rw [hQ]; field_simp; ring
  set p := Real.sqrt (Q^2-s) with hp
  have hp2 : p^2 = Q^2-s := Real.sq_sqrt (by linarith)
  set c := Real.sqrt ((m^2-t^2*s)/s) with hc
  have hc2 : c^2*s = m^2-t^2*s := by rw [hc, Real.sq_sqrt (div_nonneg (by linarith) hs.le)]; field_simp
  have hts : 2*t*s = s+m^2-μ^2 := by rw [ht]; field_simp
  have hf : f E ms μ m s = E^2-4*E*t*Q+4*(t^2+c^2)*Q^2 := by
    have : t^2+c^2 = m^2/s := by field_simp; linarith
    rw [this]; simp only [f, ← ht, ← hQ]; ring
  have key : ∀ σ : ℝ, σ^2 = 1 → IsSubPion E ms μ m s
      (fun i => (((s+m^2-μ^2)/(2*s)*(tot E i-(![E-Q,0,0,σ*p]:Fin 4→ℝ) i):ℝ):ℂ)
        + Complex.I*(((![-σ*c*p,0,0,c*Q]:Fin 4→ℝ) i:ℝ):ℂ)) := by
    intro σ hσ
    have g : (σ*p)^2 = Q^2-s := by rw [mul_pow, hσ, hp2]; ring
    refine ⟨![E-Q,0,0,σ*p], ![-σ*c*p,0,0,c*Q], ?_, ?_, ?_, hs, ?_, ?_, rfl, ?_, ?_⟩
    · simpa using hk0
    · simp [mink]; nlinarith
    · simp [mink, tot]; nlinarith
    · simpa using hQ0
    · simp [mink, tot]; ring
    · rw [← ht]; apply Complex.ext
      · simp [minkC, tot, ← Complex.ofReal_pow]; linear_combination (-t^2-c^2)*g+hc2
      · simp [minkC, tot, ← Complex.ofReal_pow]; ring
    · rw [← ht]; apply Complex.ext
      · simp [minkC, tot, ← Complex.ofReal_pow]; linear_combination (-(1-t)^2-c^2)*g+hc2-hts
      · simp [minkC, tot, ← Complex.ofReal_pow]; ring
  refine ⟨_, _, key 1 (by norm_num), key (-1) (by norm_num), ?_⟩
  rw [hf]; apply Complex.ext
  · simp [Wsq, minkC, tot, ← ht, ← Complex.ofReal_pow]; ring
  · have hh : ∀ x : ℝ, ((x : ℂ)^2).im = 0 := fun x => by rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _
    simp [Wsq, minkC, tot, ← ht, hh]

end NPiPi
