import Mathlib
import Target

private lemma fredkin_schmidt_2 {d : ℕ} (ψ : Fin 2 × Fin d → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ (φ : Fin 2 × Fin 2 → ℂ) (U : Matrix (Fin d) (Fin 2) ℂ),
      star φ ⬝ᵥ φ = 1 ∧
      (∀ b : Fin 2, ∀ a : Fin d,
        ψ (b, a) = Finset.univ.sum (fun c : Fin 2 => U a c * φ (b, c))) ∧
      (∀ b : Fin 2, ∀ c : Fin 2,
        Finset.univ.sum (fun c' : Fin 2 =>
          (U.conjTranspose * U) c c' * φ (b, c')) = φ (b, c)) := by
  classical
  let v0 : Fin d → ℂ := fun a => ψ (0, a)
  let v1 : Fin d → ℂ := fun a => ψ (1, a)
  let n0 : ℝ := Finset.univ.sum (fun a : Fin d => Complex.normSq (v0 a))
  let n1 : ℝ := Finset.univ.sum (fun a : Fin d => Complex.normSq (v1 a))
  have hn0_nonneg : 0 ≤ n0 := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have hn1_nonneg : 0 ≤ n1 := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have hstar_mul : ∀ z : ℂ, star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsum_n : n0 + n1 = 1 := by
    have hre := congrArg Complex.re hψ
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.add_re, Complex.one_re, Complex.re_sum, hstar_mul, Complex.ofReal_re] at hre
    exact hre
  by_cases hn0 : n0 = 0
  · have hv0 : ∀ a : Fin d, v0 a = 0 := by
      intro a
      have hle : Complex.normSq (v0 a) ≤ n0 :=
        Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ a)
      exact Complex.normSq_eq_zero.mp (le_antisymm (hn0 ▸ hle) (Complex.normSq_nonneg _))
    have hn1_eq : n1 = 1 := by linarith
    let U : Matrix (Fin d) (Fin 2) ℂ := Matrix.of fun a c => if c = 0 then v1 a else 0
    refine ⟨fun p => if p = (1, 0) then 1 else 0, U, ?_, ?_, ?_⟩
    · simp [dotProduct]
    · intro b a
      fin_cases b
      · simp [v0] at hv0
        simp [U, hv0 a]
      · simp [U, v1]
    · have hU00 : (U.conjTranspose * U) 0 0 = 1 := by
        rw [Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply, ↓reduceIte, hstar_mul]
        rw [← Complex.ofReal_sum]
        change ((n1 : ℝ) : ℂ) = 1
        rw [hn1_eq, Complex.ofReal_one]
      have hU10 : (U.conjTranspose * U) 1 0 = 0 := by
        rw [Matrix.mul_apply]
        simp [Matrix.conjTranspose_apply, U]
      intro b c
      fin_cases b <;> fin_cases c <;> simp [hU00, hU10]
  · have hn0_pos : 0 < n0 := lt_of_le_of_ne hn0_nonneg (Ne.symm hn0)
    have hsq0_pos : 0 < Real.sqrt n0 := Real.sqrt_pos.mpr hn0_pos
    have hsq0_ne : ((Real.sqrt n0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsq0_pos)
    have hn0_ne : ((n0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hn0_pos)
    let u0 : Fin d → ℂ := fun a => (((Real.sqrt n0 : ℝ) : ℂ)⁻¹) * v0 a
    let ip : ℂ := Finset.univ.sum (fun a : Fin d => star (v0 a) * v1 a)
    let w1 : Fin d → ℂ := fun a => v1 a - (ip / ((n0 : ℝ) : ℂ)) * v0 a
    let r : ℝ := Finset.univ.sum (fun a : Fin d => Complex.normSq (w1 a))
    have hr_nonneg : 0 ≤ r := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
    have hv0_ip : Finset.univ.sum (fun a : Fin d => star (v0 a) * v0 a) = ((n0 : ℝ) : ℂ) := by
      simp only [hstar_mul, n0, Complex.ofReal_sum]
    have hu0_norm : Finset.univ.sum (fun a : Fin d => star (u0 a) * u0 a) = 1 := by
      have h1 : ∀ a : Fin d, star (u0 a) * u0 a = (((n0 : ℝ) : ℂ)⁻¹) * (star (v0 a) * v0 a) := by
        intro a
        have hsq : (((Real.sqrt n0 : ℝ) : ℂ)⁻¹) * (((Real.sqrt n0 : ℝ) : ℂ)⁻¹) =
            (((n0 : ℝ) : ℂ)⁻¹) := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hn0_nonneg]
        simp only [u0, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
        linear_combination ((starRingEnd ℂ) (v0 a) * v0 a) * hsq
      simp only [h1, ← Finset.mul_sum, hv0_ip, inv_mul_cancel₀ hn0_ne]
    have hv0_w1 : Finset.univ.sum (fun a : Fin d => star (v0 a) * w1 a) = 0 := by
      simp only [w1, mul_sub, Finset.sum_sub_distrib]
      have h2 : Finset.univ.sum (fun a : Fin d => star (v0 a) * (ip / (n0 : ℂ) * v0 a)) =
          (ip / (n0 : ℂ)) * Finset.univ.sum (fun a : Fin d => star (v0 a) * v0 a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      rw [h2, hv0_ip, div_mul_cancel₀ _ hn0_ne]
      exact sub_self ip
    have hu0_w1 : Finset.univ.sum (fun a : Fin d => star (u0 a) * w1 a) = 0 := by
      have h3 : Finset.univ.sum (fun a : Fin d => star (u0 a) * w1 a) =
          (((Real.sqrt n0 : ℝ) : ℂ)⁻¹) * Finset.univ.sum (fun a : Fin d => star (v0 a) * w1 a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        simp only [u0, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
        ring
      rw [h3, hv0_w1, mul_zero]
    have hpyth : Complex.normSq ip / n0 + r = n1 := by
      have hv1_eq : ∀ a : Fin d, v1 a = w1 a + (ip / (n0 : ℂ)) * v0 a := by
        intro a; simp only [w1]; ring
      have hw1_v0 : Finset.univ.sum (fun a : Fin d => star (w1 a) * v0 a) = 0 := by
        have hst := congrArg star hv0_w1
        simp only [star_sum, star_mul', star_star, star_zero] at hst
        simpa only [mul_comm] using hst
      have hexp : ∀ a : Fin d, star (v1 a) * v1 a =
          star (w1 a) * w1 a + (ip / (n0 : ℂ)) * (star (w1 a) * v0 a) +
          star (ip / (n0 : ℂ)) * (star (v0 a) * w1 a) +
          (star (ip / (n0 : ℂ)) * (ip / (n0 : ℂ))) * (star (v0 a) * v0 a) := by
        intro a
        rw [hv1_eq a]
        simp only [star_add, star_mul']
        ring
      have hsum_v1 : Finset.univ.sum (fun a : Fin d => star (v1 a) * v1 a) =
          ((r : ℝ) : ℂ) + ((Complex.normSq ip / n0 : ℝ) : ℂ) := by
        simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hw1_v0, hv0_w1, hv0_ip,
          mul_zero, add_zero]
        have hr_c : Finset.univ.sum (fun a : Fin d => star (w1 a) * w1 a) = ((r : ℝ) : ℂ) := by
          simp only [hstar_mul, r, Complex.ofReal_sum]
        rw [hr_c]
        congr 1
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_div]
        have hnip : (starRingEnd ℂ) ip * ip = ((Complex.normSq ip : ℝ) : ℂ) := hstar_mul ip
        field_simp [hn0_ne]
        rw [hnip]
      have hsum_v1' : Finset.univ.sum (fun a : Fin d => star (v1 a) * v1 a) = ((n1 : ℝ) : ℂ) := by
        simp only [hstar_mul, n1, Complex.ofReal_sum]
      have hre := congrArg Complex.re (hsum_v1.symm.trans hsum_v1')
      simp only [Complex.add_re, Complex.ofReal_re] at hre
      linarith
    have hsq2 : ((Real.sqrt n0 : ℝ) : ℂ) * ((Real.sqrt n0 : ℝ) : ℂ) = ((n0 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hn0_nonneg]
    have hsq2_pow : ((Real.sqrt n0 : ℝ) : ℂ) ^ 2 = ((n0 : ℝ) : ℂ) := by
      rw [pow_two, hsq2]
    by_cases hr : r = 0
    · have hw1_zero : ∀ a : Fin d, w1 a = 0 := by
        intro a
        have hle : Complex.normSq (w1 a) ≤ r :=
          Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ a)
        exact Complex.normSq_eq_zero.mp (le_antisymm (hr ▸ hle) (Complex.normSq_nonneg _))
      let φ : Fin 2 × Fin 2 → ℂ := fun p =>
        if p = (0, 0) then ((Real.sqrt n0 : ℝ) : ℂ)
        else if p = (1, 0) then ip / ((Real.sqrt n0 : ℝ) : ℂ)
        else 0
      let U : Matrix (Fin d) (Fin 2) ℂ := Matrix.of fun a c => if c = 0 then u0 a else 0
      refine ⟨φ, U, ?_, ?_, ?_⟩
      · have hφ00 : φ (0, 0) = ((Real.sqrt n0 : ℝ) : ℂ) := by simp [φ]
        have hφ01 : φ (0, 1) = 0 := by simp [φ]
        have hφ10 : φ (1, 0) = ip / ((Real.sqrt n0 : ℝ) : ℂ) := by simp [φ]
        have hφ11 : φ (1, 1) = 0 := by simp [φ]
        simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
          hφ00, hφ01, hφ10, hφ11, star_zero, mul_zero, add_zero]
        rw [Complex.star_def, Complex.conj_ofReal, hsq2]
        rw [← Complex.star_def, star_div₀, Complex.star_def, Complex.conj_ofReal]
        have hnip : (starRingEnd ℂ) ip * ip = ((Complex.normSq ip : ℝ) : ℂ) := hstar_mul ip
        have hdiv : (starRingEnd ℂ) ip / ((Real.sqrt n0 : ℝ) : ℂ) *
            (ip / ((Real.sqrt n0 : ℝ) : ℂ)) = ((Complex.normSq ip / n0 : ℝ) : ℂ) := by
          rw [div_mul_div_comm, hnip, hsq2, Complex.ofReal_div]
        rw [hdiv, ← Complex.ofReal_add]
        have : n0 + Complex.normSq ip / n0 = 1 := by linarith
        rw [this, Complex.ofReal_one]
      · intro b a
        fin_cases b
        · simp only [Fin.sum_univ_two, U, Matrix.of_apply, φ, Fin.isValue, ↓reduceIte,
            one_ne_zero, zero_mul, add_zero, u0]
          change v0 a = (((Real.sqrt n0 : ℝ) : ℂ)⁻¹ * v0 a) * ((Real.sqrt n0 : ℝ) : ℂ)
          field_simp [hsq0_ne]
        · simp only [Fin.sum_univ_two, U, Matrix.of_apply, φ, Fin.isValue, ↓reduceIte,
            one_ne_zero, zero_mul, add_zero, u0]
          have hv1a : v1 a = (ip / (n0 : ℂ)) * v0 a := sub_eq_zero.mp (hw1_zero a)
          change v1 a = (((Real.sqrt n0 : ℝ) : ℂ)⁻¹ * v0 a) * (ip / ((Real.sqrt n0 : ℝ) : ℂ))
          rw [hv1a]
          field_simp [hsq0_ne, hn0_ne]
          rw [hsq2_pow]
          ring
      · have hU00 : (U.conjTranspose * U) 0 0 = 1 := by
          rw [Matrix.mul_apply]
          simpa [Matrix.conjTranspose_apply, U, Complex.star_def] using hu0_norm
        have hU10 : (U.conjTranspose * U) 1 0 = 0 := by
          rw [Matrix.mul_apply]
          simp [Matrix.conjTranspose_apply, U]
        intro b c
        fin_cases b <;> fin_cases c <;> simp [φ, hU00, hU10]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr)
      have hsqr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
      have hsqr_ne : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsqr_pos)
      have hr_ne : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
      let u1 : Fin d → ℂ := fun a => (((Real.sqrt r : ℝ) : ℂ)⁻¹) * w1 a
      have hu1_norm : Finset.univ.sum (fun a : Fin d => star (u1 a) * u1 a) = 1 := by
        have hw1_ip : Finset.univ.sum (fun a : Fin d => star (w1 a) * w1 a) = ((r : ℝ) : ℂ) := by
          simp only [hstar_mul, r, Complex.ofReal_sum]
        have h1 : ∀ a : Fin d, star (u1 a) * u1 a = (((r : ℝ) : ℂ)⁻¹) * (star (w1 a) * w1 a) := by
          intro a
          have hsq : (((Real.sqrt r : ℝ) : ℂ)⁻¹) * (((Real.sqrt r : ℝ) : ℂ)⁻¹) =
              (((r : ℝ) : ℂ)⁻¹) := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr_nonneg]
          simp only [u1, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
          linear_combination ((starRingEnd ℂ) (w1 a) * w1 a) * hsq
        simp only [h1, ← Finset.mul_sum, hw1_ip, inv_mul_cancel₀ hr_ne]
      have hu0_u1 : Finset.univ.sum (fun a : Fin d => star (u0 a) * u1 a) = 0 := by
        have h1 : Finset.univ.sum (fun a : Fin d => star (u0 a) * u1 a) =
            (((Real.sqrt r : ℝ) : ℂ)⁻¹) * Finset.univ.sum (fun a : Fin d => star (u0 a) * w1 a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => by simp only [u1]; ring)
        rw [h1, hu0_w1, mul_zero]
      have hu1_u0 : Finset.univ.sum (fun a : Fin d => star (u1 a) * u0 a) = 0 := by
        have hst : star (Finset.univ.sum (fun a : Fin d => star (u0 a) * u1 a)) = 0 := by
          rw [hu0_u1, star_zero]
        rw [star_sum] at hst
        have heq : Finset.univ.sum (fun a : Fin d => star (u1 a) * u0 a) =
            Finset.univ.sum (fun a : Fin d => star (star (u0 a) * u1 a)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [star_mul (star (u0 a)) (u1 a), star_star, mul_comm]
        rw [heq, hst]
      let φ : Fin 2 × Fin 2 → ℂ := fun p =>
        if p = (0, 0) then ((Real.sqrt n0 : ℝ) : ℂ)
        else if p = (1, 0) then ip / ((Real.sqrt n0 : ℝ) : ℂ)
        else if p = (1, 1) then ((Real.sqrt r : ℝ) : ℂ)
        else 0
      let U : Matrix (Fin d) (Fin 2) ℂ := Matrix.of fun a c => if c = 0 then u0 a else u1 a
      have hφ00 : φ (0, 0) = ((Real.sqrt n0 : ℝ) : ℂ) := by simp [φ]
      have hφ01 : φ (0, 1) = 0 := by simp [φ]
      have hφ10 : φ (1, 0) = ip / ((Real.sqrt n0 : ℝ) : ℂ) := by simp [φ]
      have hφ11 : φ (1, 1) = ((Real.sqrt r : ℝ) : ℂ) := by simp [φ]
      refine ⟨φ, U, ?_, ?_, ?_⟩
      · simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply,
          hφ00, hφ01, hφ10, hφ11, star_zero, mul_zero, add_zero]
        rw [Complex.star_def, Complex.conj_ofReal, hsq2]
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr_nonneg]
        have hnip : (starRingEnd ℂ) ip * ip = ((Complex.normSq ip : ℝ) : ℂ) := hstar_mul ip
        have hdiv : (starRingEnd ℂ) (ip / ((Real.sqrt n0 : ℝ) : ℂ)) *
            (ip / ((Real.sqrt n0 : ℝ) : ℂ)) = ((Complex.normSq ip / n0 : ℝ) : ℂ) := by
          rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, hnip, hsq2, Complex.ofReal_div]
        rw [hdiv, ← Complex.ofReal_add, ← Complex.ofReal_add]
        have : n0 + (Complex.normSq ip / n0 + r) = 1 := by linarith
        rw [this, Complex.ofReal_one]
      · intro b a
        fin_cases b
        · rw [Fin.sum_univ_two]
          change v0 a = U a 0 * φ (0, 0) + U a 1 * φ (0, 1)
          rw [hφ00, hφ01, mul_zero, add_zero]
          simp only [U, Matrix.of_apply, ↓reduceIte, u0]
          field_simp [hsq0_ne]
        · rw [Fin.sum_univ_two]
          change v1 a = U a 0 * φ (1, 0) + U a 1 * φ (1, 1)
          rw [hφ10, hφ11]
          simp only [U, Matrix.of_apply, ↓reduceIte, one_ne_zero, u0, u1]
          have h1 : (((Real.sqrt r : ℝ) : ℂ)⁻¹ * w1 a) * ((Real.sqrt r : ℝ) : ℂ) = w1 a := by
            field_simp [hsqr_ne]
          have h2 : (((Real.sqrt n0 : ℝ) : ℂ)⁻¹ * v0 a) * (ip / ((Real.sqrt n0 : ℝ) : ℂ)) =
              (ip / (n0 : ℂ)) * v0 a := by
            field_simp [hsq0_ne, hn0_ne]
            rw [hsq2_pow]
            ring
          rw [h1, h2]
          simp only [w1]
          ring
      · have hUU : U.conjTranspose * U = 1 := by
          ext c1 c2
          fin_cases c1 <;> fin_cases c2
          · rw [Matrix.mul_apply]; simpa [Matrix.conjTranspose_apply, U, Complex.star_def] using hu0_norm
          · rw [Matrix.mul_apply]; simpa [Matrix.conjTranspose_apply, U, Complex.star_def] using hu0_u1
          · rw [Matrix.mul_apply]; simpa [Matrix.conjTranspose_apply, U, Complex.star_def] using hu1_u0
          · rw [Matrix.mul_apply]; simpa [Matrix.conjTranspose_apply, U, Complex.star_def] using hu1_norm
        intro b c
        rw [hUU]
        simp [Matrix.one_apply]

private lemma hermitian_ker_finrank_eq_card {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (μ : ℝ) :
    Module.finrank ℂ (LinearMap.ker (A - ((μ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).mulVecLin) =
      (Finset.univ.filter (fun i : n => hA.eigenvalues i = μ)).card := by
  classical
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hU1 : U * U.conjTranspose = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU2 : U.conjTranspose * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => ((hA.eigenvalues i - μ : ℝ) : ℂ))
  have hAD : A - ((μ : ℝ) : ℂ) • (1 : Matrix n n ℂ) = U * D * U.conjTranspose := by
    have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * U.conjTranspose := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
    have h1 : ((μ : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        U * Matrix.diagonal (fun _ : n => ((μ : ℝ) : ℂ)) * U.conjTranspose := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU1]
    rw [hspec, h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij]
  let e1 : LinearMap.ker (A - ((μ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker D.mulVecLin :=
    { toFun := fun v => ⟨U.conjTranspose.mulVec v.1, by
        rcases v with ⟨v, hv⟩
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        have h := congrArg (fun w => U.conjTranspose.mulVec w) hv
        rw [hAD, Matrix.mulVec_zero] at h
        calc
          D.mulVec (U.conjTranspose.mulVec v)
              = (1 * D * U.conjTranspose).mulVec v := by
                rw [Matrix.one_mul, Matrix.mulVec_mulVec]
          _ = (U.conjTranspose * U * D * U.conjTranspose).mulVec v := by rw [hU2]
          _ = U.conjTranspose.mulVec ((U * D * U.conjTranspose).mulVec v) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := h⟩
      invFun := fun w => ⟨U.mulVec w.1, by
        rcases w with ⟨w, hw⟩
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
        rw [hAD]
        calc
          (U * D * U.conjTranspose).mulVec (U.mulVec w)
              = (U * D * (U.conjTranspose * U)).mulVec w := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = U.mulVec (D.mulVec w) := by rw [hU2, Matrix.mul_one, Matrix.mulVec_mulVec]
          _ = 0 := by rw [hw, Matrix.mulVec_zero]⟩
      map_add' := fun _ _ => Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (Matrix.mulVec_smul _ _ _)
      left_inv := fun v => Subtype.ext (by
        simp only [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec])
      right_inv := fun w => Subtype.ext (by
        simp only [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]) }
  let S := { i : n // hA.eigenvalues i = μ }
  let e2 : LinearMap.ker D.mulVecLin ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun w i => w.1 i.1
      invFun := fun f => ⟨fun i => if h : hA.eigenvalues i = μ then f ⟨i, h⟩ else 0, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext i
        simp only [D, Matrix.mulVec_diagonal, Pi.zero_apply]
        by_cases h : hA.eigenvalues i = μ
        · simp [h]
        · simp [h]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun w => Subtype.ext (by
        ext i
        have hw : D.mulVec w.1 = 0 := w.2
        have hwi := congrFun hw i
        simp only [D, Matrix.mulVec_diagonal, Pi.zero_apply] at hwi
        by_cases h : hA.eigenvalues i = μ
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have hne : ((hA.eigenvalues i - μ : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h)
          exact ((mul_eq_zero.mp hwi).resolve_left hne).symm)
      right_inv := fun f => by
        ext i
        simp [i.2] }
  rw [(e1.trans e2).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

private lemma sum_eigenvalues_eq_of_conj {n m : Type} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (P : Matrix n n ℂ) (hP : P.IsHermitian)
    (Q : Matrix m m ℂ) (hQ : Q.IsHermitian)
    (U : Matrix n m ℂ)
    (hPQ : P = U * Q * U.conjTranspose)
    (hUQ : U.conjTranspose * U * Q = Q)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    Finset.univ.sum (fun i : n => f (hP.eigenvalues i)) =
      Finset.univ.sum (fun j : m => f (hQ.eigenvalues j)) := by
  classical
  let S : Finset ℝ :=
    ((Finset.univ.image hP.eigenvalues) ∪ (Finset.univ.image hQ.eigenvalues)).filter (· ≠ 0)
  have hsum : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian),
      (∀ i, hA.eigenvalues i ≠ 0 → hA.eigenvalues i ∈ S) →
      Finset.univ.sum (fun i : ι => f (hA.eigenvalues i)) =
        Finset.sum S (fun μ => ((Finset.univ.filter (fun i : ι => hA.eigenvalues i = μ)).card : ℝ) * f μ) := by
    intro ι _ _ A hA hsub
    have h1 : Finset.univ.sum (fun i : ι => f (hA.eigenvalues i)) =
        Finset.sum (Finset.univ.filter (fun i : ι => hA.eigenvalues i ≠ 0))
          (fun i => f (hA.eigenvalues i)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      rw [hi, hf0]
    rw [h1]
    have h2 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun i : ι => hA.eigenvalues i ≠ 0))
      (t := S) (g := hA.eigenvalues) (f := fun i => f (hA.eigenvalues i))
      (fun i hi => hsub i (Finset.mem_filter.mp hi).2)
    rw [← h2]
    refine Finset.sum_congr rfl (fun μ hμ => ?_)
    have hμ0 : μ ≠ 0 := (Finset.mem_filter.mp hμ).2
    have hfilt : (Finset.univ.filter (fun i : ι => hA.eigenvalues i ≠ 0)).filter
        (fun i => hA.eigenvalues i = μ) = Finset.univ.filter (fun i : ι => hA.eigenvalues i = μ) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hμ0, h⟩⟩
    rw [hfilt]
    calc
      Finset.sum (Finset.univ.filter (fun i : ι => hA.eigenvalues i = μ))
          (fun i => f (hA.eigenvalues i))
          = Finset.sum (Finset.univ.filter (fun i : ι => hA.eigenvalues i = μ)) (fun _ => f μ) :=
        Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
      _ = ((Finset.univ.filter (fun i : ι => hA.eigenvalues i = μ)).card : ℝ) * f μ := by
        rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum P hP (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩)]
  rw [hsum Q hQ (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), hj⟩)]
  refine Finset.sum_congr rfl (fun μ hμ => ?_)
  have hμ0 : μ ≠ 0 := (Finset.mem_filter.mp hμ).2
  have hμc : ((μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0
  congr 1
  norm_cast
  rw [← hermitian_ker_finrank_eq_card P hP μ, ← hermitian_ker_finrank_eq_card Q hQ μ]
  have hkerP : ∀ w : n → ℂ, w ∈ LinearMap.ker (P - ((μ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).mulVecLin ↔
      P.mulVec w = ((μ : ℝ) : ℂ) • w := by
    intro w
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
  have hkerQ : ∀ v : m → ℂ, v ∈ LinearMap.ker (Q - ((μ : ℝ) : ℂ) • (1 : Matrix m m ℂ)).mulVecLin ↔
      Q.mulVec v = ((μ : ℝ) : ℂ) • v := by
    intro v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
  let e : LinearMap.ker (P - ((μ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker (Q - ((μ : ℝ) : ℂ) • (1 : Matrix m m ℂ)).mulVecLin :=
    { toFun := fun w => ⟨U.conjTranspose.mulVec w.1, by
        rcases w with ⟨w, hw⟩
        rw [hkerQ]
        have hw' := (hkerP w).mp hw
        calc
          Q.mulVec (U.conjTranspose.mulVec w)
              = (U.conjTranspose * U * Q).mulVec (U.conjTranspose.mulVec w) := by rw [hUQ]
          _ = U.conjTranspose.mulVec ((U * Q * U.conjTranspose).mulVec w) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = U.conjTranspose.mulVec (P.mulVec w) := by rw [← hPQ]
          _ = U.conjTranspose.mulVec (((μ : ℝ) : ℂ) • w) := by rw [hw']
          _ = ((μ : ℝ) : ℂ) • U.conjTranspose.mulVec w := Matrix.mulVec_smul _ _ _⟩
      invFun := fun v => ⟨U.mulVec v.1, by
        rcases v with ⟨v, hv⟩
        rw [hkerP]
        have hv' := (hkerQ v).mp hv
        have hUUv : U.conjTranspose.mulVec (U.mulVec v) = v := by
          have h1 : ((μ : ℝ) : ℂ) • U.conjTranspose.mulVec (U.mulVec v) = ((μ : ℝ) : ℂ) • v := by
            calc
              ((μ : ℝ) : ℂ) • U.conjTranspose.mulVec (U.mulVec v)
                  = (U.conjTranspose * U).mulVec (((μ : ℝ) : ℂ) • v) := by
                    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
              _ = (U.conjTranspose * U * Q).mulVec v := by rw [← hv', Matrix.mulVec_mulVec]
              _ = Q.mulVec v := by rw [hUQ]
              _ = ((μ : ℝ) : ℂ) • v := hv'
          exact smul_right_injective (m → ℂ) hμc h1
        calc
          P.mulVec (U.mulVec v)
              = (U * Q * U.conjTranspose).mulVec (U.mulVec v) := by rw [hPQ]
          _ = U.mulVec (Q.mulVec (U.conjTranspose.mulVec (U.mulVec v))) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = U.mulVec (Q.mulVec v) := by rw [hUUv]
          _ = U.mulVec (((μ : ℝ) : ℂ) • v) := by rw [hv']
          _ = ((μ : ℝ) : ℂ) • U.mulVec v := Matrix.mulVec_smul _ _ _⟩
      map_add' := fun _ _ => Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (Matrix.mulVec_smul _ _ _)
      left_inv := fun w => Subtype.ext (by
        rcases w with ⟨w, hw⟩
        have hw' := (hkerP w).mp hw
        have hQw : Q.mulVec (U.conjTranspose.mulVec w) =
            ((μ : ℝ) : ℂ) • U.conjTranspose.mulVec w := by
          calc
            Q.mulVec (U.conjTranspose.mulVec w)
                = (U.conjTranspose * U * Q).mulVec (U.conjTranspose.mulVec w) := by rw [hUQ]
            _ = U.conjTranspose.mulVec ((U * Q * U.conjTranspose).mulVec w) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = U.conjTranspose.mulVec (P.mulVec w) := by rw [← hPQ]
            _ = ((μ : ℝ) : ℂ) • U.conjTranspose.mulVec w := by rw [hw', Matrix.mulVec_smul]
        have h1 : ((μ : ℝ) : ℂ) • U.mulVec (U.conjTranspose.mulVec w) = ((μ : ℝ) : ℂ) • w := by
          calc
            ((μ : ℝ) : ℂ) • U.mulVec (U.conjTranspose.mulVec w)
                = U.mulVec (((μ : ℝ) : ℂ) • U.conjTranspose.mulVec w) := (Matrix.mulVec_smul _ _ _).symm
            _ = U.mulVec (Q.mulVec (U.conjTranspose.mulVec w)) := by rw [← hQw]
            _ = (U * Q * U.conjTranspose).mulVec w := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = P.mulVec w := by rw [← hPQ]
            _ = ((μ : ℝ) : ℂ) • w := hw'
        exact smul_right_injective (n → ℂ) hμc h1)
      right_inv := fun v => Subtype.ext (by
        rcases v with ⟨v, hv⟩
        have hv' := (hkerQ v).mp hv
        have h1 : ((μ : ℝ) : ℂ) • U.conjTranspose.mulVec (U.mulVec v) = ((μ : ℝ) : ℂ) • v := by
          calc
            ((μ : ℝ) : ℂ) • U.conjTranspose.mulVec (U.mulVec v)
                = (U.conjTranspose * U).mulVec (((μ : ℝ) : ℂ) • v) := by
                  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
            _ = (U.conjTranspose * U * Q).mulVec v := by rw [← hv', Matrix.mulVec_mulVec]
            _ = Q.mulVec v := by rw [hUQ]
            _ = ((μ : ℝ) : ℂ) • v := hv'
        exact smul_right_injective (m → ℂ) hμc h1) }
  exact e.finrank_eq

private lemma matrix_posSemidef_mul_conjTranspose {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [PartialOrder ℂ] [StarOrderedRing ℂ] (A : Matrix m n ℂ) :
    (A * A.conjTranspose).PosSemidef := by
  have h : A * A.conjTranspose = A.conjTranspose.conjTranspose * A.conjTranspose := by
    rw [Matrix.conjTranspose_conjTranspose]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self A.conjTranspose

private abbrev piProdEquiv {ι : Type*} {α β : ι → Type*} :
    ((i : ι) → α i × β i) ≃ ((i : ι) → α i) × ((i : ι) → β i) :=
  { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
    invFun := fun p i => (p.1 i, p.2 i)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private lemma cstar_spectrum_eq_matrix_spectrum {n : Type} [Fintype n] [DecidableEq n]
    [PartialOrder ℂ] [StarOrderedRing ℂ] (A : Matrix n n ℂ) :
    spectrum ℝ (CStarMatrix.ofMatrix A) = spectrum ℝ A := by
  let e : CStarMatrix n n ℂ ≃ₐ[ℝ] Matrix n n ℂ :=
    { toEquiv := CStarMatrix.ofMatrix.symm
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact (AlgEquiv.spectrum_eq e (CStarMatrix.ofMatrix A)).symm

private lemma cstar_cfc_eq_matrix_cfc {n : Type} [Fintype n] [DecidableEq n]
    [PartialOrder ℂ] [StarOrderedRing ℂ]
    [ContinuousFunctionalCalculus ℝ (CStarMatrix n n ℂ) IsSelfAdjoint]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ A)) :
    CStarMatrix.ofMatrix.symm
      (cfc (p := IsSelfAdjoint) f (CStarMatrix.ofMatrix A)) =
      cfc (p := IsSelfAdjoint) f A := by
  let e : CStarMatrix n n ℂ ≃⋆ₐ[ℝ] Matrix n n ℂ :=
    { toEquiv := CStarMatrix.ofMatrix.symm
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  have he_cont : Continuous (e : CStarMatrix n n ℂ → Matrix n n ℂ) :=
    CStarMatrix.ofMatrixL.symm.continuous
  have hf' : ContinuousOn f (spectrum ℝ (CStarMatrix.ofMatrix A)) := by
    rwa [cstar_spectrum_eq_matrix_spectrum]
  have h := StarAlgHomClass.map_cfc (R := ℝ) (p := IsSelfAdjoint) (q := IsSelfAdjoint)
    e f (CStarMatrix.ofMatrix A) (hf := hf') (hφ := he_cont) (ha := hA) (hφa := hA)
  exact h

private lemma trace_cstar_mul_log_eq_sum_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    [PartialOrder ℂ] [StarOrderedRing ℂ]
    [ContinuousFunctionalCalculus ℝ (CStarMatrix n n ℂ) IsSelfAdjoint]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    let rho : CStarMatrix n n ℂ := CStarMatrix.ofMatrix A
    (Matrix.trace (CStarMatrix.ofMatrix.symm (rho * CFC.log rho))).re =
      Finset.univ.sum (fun i : n => hA.eigenvalues i * Real.log (hA.eigenvalues i)) := by
  intro rho
  have hlog : CStarMatrix.ofMatrix.symm (CFC.log rho) = hA.cfc Real.log := by
    have h1 : CStarMatrix.ofMatrix.symm (CFC.log rho) =
        CStarMatrix.ofMatrix.symm (cfc (p := IsSelfAdjoint) Real.log rho) := rfl
    have hf_cont : ContinuousOn Real.log (spectrum ℝ A) := by
      have hfin : (spectrum ℝ A).Finite := by
        rw [hA.spectrum_real_eq_range_eigenvalues]
        exact Set.finite_range _
      let : DiscreteTopology (spectrum ℝ A) := isDiscrete_iff_discreteTopology.mp hfin.isDiscrete
      exact continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology
    rw [h1, cstar_cfc_eq_matrix_cfc A hA Real.log hf_cont, Matrix.IsHermitian.cfc_eq hA Real.log]
  have htr : Matrix.trace (CStarMatrix.ofMatrix.symm (rho * CFC.log rho)) =
      Finset.univ.sum (fun i : n => ((hA.eigenvalues i * Real.log (hA.eigenvalues i) : ℝ) : ℂ)) := by
    change Matrix.trace (A * CStarMatrix.ofMatrix.symm (CFC.log rho)) = _
    rw [hlog]
    nth_rw 1 [hA.spectral_theorem]
    rw [Matrix.IsHermitian.cfc]
    simp only [Unitary.conjStarAlgAut_apply]
    let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
    have hU2 : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hmul : (U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U) *
        (U * Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ hA.eigenvalues) * star U) =
        (U * (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ hA.eigenvalues))) * star U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU2, Matrix.one_mul]
    calc
      Matrix.trace ((U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U) *
          (U * Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ hA.eigenvalues) * star U))
          = Matrix.trace ((U * (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
              Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ hA.eigenvalues))) * star U) := by
            rw [hmul]
      _ = Matrix.trace (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
            Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ hA.eigenvalues)) := by
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
      _ = Finset.univ.sum (fun i : n =>
            ((hA.eigenvalues i * Real.log (hA.eigenvalues i) : ℝ) : ℂ)) := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp [Function.comp_apply, Complex.ofReal_mul]
  rw [htr, Complex.re_sum]
  simp [Complex.ofReal_re]

private lemma trace_cstar_mul_log_eq_trace_cfc_mul_log {n : Type} [Fintype n] [DecidableEq n]
    [PartialOrder ℂ] [StarOrderedRing ℂ]
    [ContinuousFunctionalCalculus ℝ (CStarMatrix n n ℂ) IsSelfAdjoint]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    let rho : CStarMatrix n n ℂ := CStarMatrix.ofMatrix A
    (Matrix.trace (CStarMatrix.ofMatrix.symm (rho * CFC.log rho))).re =
      (Matrix.trace (CStarMatrix.ofMatrix.symm
        (cfc (p := IsSelfAdjoint) (fun x : ℝ => x * Real.log x) rho))).re := by
  intro rho
  rw [trace_cstar_mul_log_eq_sum_eigenvalues A hA]
  rw [cstar_cfc_eq_matrix_cfc A hA (fun x : ℝ => x * Real.log x) Real.continuous_mul_log.continuousOn,
    Matrix.IsHermitian.cfc_eq hA (fun x : ℝ => x * Real.log x), Matrix.IsHermitian.cfc]
  simp only [Unitary.conjStarAlgAut_apply]
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Function.comp_apply]

private lemma fredkin_inner_eq {d : ℕ}
    (ψ : Fin 2 × Fin d → ℂ) (φ : Fin 2 × Fin 2 → ℂ) (U : Matrix (Fin d) (Fin 2) ℂ)
    (h1 : ∀ b : Fin 2, ∀ a : Fin d,
      ψ (b, a) = Finset.univ.sum (fun c : Fin 2 => U a c * φ (b, c)))
    (h2 : ∀ b : Fin 2, ∀ c : Fin 2,
      Finset.univ.sum (fun c' : Fin 2 =>
        (U.conjTranspose * U) c c' * φ (b, c')) = φ (b, c))
    (b b' : Fin 2) :
    Finset.univ.sum (fun a : Fin d => ψ (b, a) * star (ψ (b', a))) =
      Finset.univ.sum (fun c : Fin 2 => φ (b, c) * star (φ (b', c))) := by
  have hexp : Finset.univ.sum (fun a : Fin d => ψ (b, a) * star (ψ (b', a))) =
      Finset.univ.sum (fun c' : Fin 2 =>
        star (φ (b', c')) *
          Finset.univ.sum (fun c : Fin 2 => (U.conjTranspose * U) c' c * φ (b, c))) := by
    calc
      Finset.univ.sum (fun a : Fin d => ψ (b, a) * star (ψ (b', a)))
          = Finset.univ.sum (fun a : Fin d =>
              (Finset.univ.sum (fun c : Fin 2 => U a c * φ (b, c))) *
              Finset.univ.sum (fun c' : Fin 2 => star (U a c') * star (φ (b', c')))) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [h1 b a, h1 b' a, star_sum]
            congr 1
            refine Finset.sum_congr rfl (fun c' _ => ?_)
            rw [star_mul, mul_comm]
      _ = Finset.univ.sum (fun a : Fin d =>
            Finset.univ.sum (fun c' : Fin 2 =>
              Finset.univ.sum (fun c : Fin 2 =>
                star (φ (b', c')) * ((star (U a c') * U a c) * φ (b, c))))) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.sum_mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun c' _ => Finset.sum_congr rfl (fun c _ => by ring))
      _ = Finset.univ.sum (fun c' : Fin 2 =>
            Finset.univ.sum (fun c : Fin 2 =>
              star (φ (b', c')) * ((Finset.univ.sum (fun a : Fin d => star (U a c') * U a c)) * φ (b, c)))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun c' _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [Finset.sum_mul, Finset.mul_sum]
      _ = Finset.univ.sum (fun c' : Fin 2 =>
            star (φ (b', c')) *
              Finset.univ.sum (fun c : Fin 2 => (U.conjTranspose * U) c' c * φ (b, c))) := by
            refine Finset.sum_congr rfl (fun c' _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun c _ => ?_)
            congr 2
  rw [hexp]
  refine Finset.sum_congr rfl (fun c' _ => ?_)
  rw [h2 b c', mul_comm]

private lemma fredkin_exists_max_for_controls (controls : ℕ) (hcontrols : 0 < controls) :
    let _ : PartialOrder ℂ := Complex.partialOrder
    let _ : StarOrderedRing ℂ := RCLike.toStarOrderedRing
    let Party := Fin controls ⊕ Fin 2
    let routedQubits (bits : Party → Fin 2) : Party → Fin 2 :=
      if ∀ control : Fin controls, bits (Sum.inl control) = 1 then
        fun
          | Sum.inl control => bits (Sum.inl control)
          | Sum.inr target => bits (Sum.inr (if target = 0 then 1 else 0))
      else bits
    let values : Set ℝ :=
      { value | ∃ (cut : Finset Party) (auxDim : Party → ℕ)
          (ψ : (i : Party) → Fin 2 × Fin (auxDim i) → ℂ),
          let Left := (i : {i : Party // i ∈ cut}) → Fin 2 × Fin (auxDim i.1)
          let Right := (i : {i : Party // i ∉ cut}) → Fin 2 × Fin (auxDim i.1)
          let amplitude (x : Left) (y : Right) : ℂ :=
            let basis (i : Party) : Fin 2 × Fin (auxDim i) :=
              if h : i ∈ cut then x ⟨i, h⟩ else y ⟨i, h⟩
            let incomingBits := routedQubits (fun i => (basis i).1)
            Finset.univ.prod (fun i : Party => ψ i (incomingBits i, (basis i).2))
          let reduced : Matrix Left Left ℂ := fun x z =>
            Finset.univ.sum (fun y : Right => amplitude x y * star (amplitude z y))
          let rho : CStarMatrix Left Left ℂ := CStarMatrix.ofMatrix reduced
          cut.Nonempty ∧ cut ≠ Finset.univ ∧
          (∀ i, 0 < auxDim i) ∧ (∀ i, star (ψ i) ⬝ᵥ ψ i = 1) ∧
          value = -(Matrix.trace (CStarMatrix.ofMatrix.symm (rho * CFC.log rho))).re / Real.log 2 }
    ∃ m : ℝ, m ∈ values ∧ ∀ value ∈ values, value ≤ m := by
  classical
  intro _ _ Party routedQubits values
  let : PartialOrder ℂ := Complex.partialOrder
  let : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  have hrouted_invol : ∀ bits : Party → Fin 2, routedQubits (routedQubits bits) = bits := by
    intro bits
    by_cases hc : ∀ control : Fin controls, bits (Sum.inl control) = 1
    · have hc' : ∀ control : Fin controls, routedQubits bits (Sum.inl control) = 1 := by
        intro control
        simp [routedQubits, hc]
      ext p
      cases p with
      | inl control => simp [routedQubits, hc]
      | inr target =>
        fin_cases target <;> simp [routedQubits, hc]
    · simp [routedQubits, hc]
  let routedEquiv : (Party → Fin 2) ≃ (Party → Fin 2) :=
    { toFun := routedQubits
      invFun := routedQubits
      left_inv := hrouted_invol
      right_inv := hrouted_invol }
  let S : Set ((i : Party) → Fin 2 × Fin 2 → ℂ) := { φ | ∀ i, star (φ i) ⬝ᵥ φ i = 1 }
  have hS_nonempty : S.Nonempty := by
    refine ⟨fun _ p => if p = (0, 0) then 1 else 0, fun _ => ?_⟩
    simp [dotProduct]
  have hS_closed : IsClosed S := by
    have hEq : S = ⋂ i : Party, { φ : (i : Party) → Fin 2 × Fin 2 → ℂ | star (φ i) ⬝ᵥ φ i = 1 } := by
      ext φ; simp [S]
    rw [hEq]
    refine isClosed_iInter (fun i => ?_)
    refine isClosed_eq ?_ continuous_const
    change Continuous (fun φ : (i : Party) → Fin 2 × Fin 2 → ℂ =>
      Finset.univ.sum (fun p : Fin 2 × Fin 2 => star (φ i p) * φ i p))
    refine continuous_finsetSum _ (fun p _ => ?_)
    have hcp : Continuous (fun φ : (i : Party) → Fin 2 × Fin 2 → ℂ => φ i p) :=
      (continuous_apply p).comp (continuous_apply i)
    exact (continuous_star.comp hcp).mul hcp
  have hS_bounded : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : (i : Party) → Fin 2 × Fin 2 → ℂ)]
    refine ⟨1, fun φ hφ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 1)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 1)]
    intro p
    have hre := congrArg Complex.re (hφ i)
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
    have hterm : ∀ q : Fin 2 × Fin 2, (star (φ i q) * φ i q).re = ‖φ i q‖ ^ 2 := by
      intro q
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
    simp only [hterm] at hre
    have hle : ‖φ i p‖ ^ 2 ≤ 1 := by
      rw [← hre]
      exact Finset.single_le_sum (f := fun q => ‖φ i q‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
    nlinarith [norm_nonneg (φ i p)]
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bounded
  let validCuts : Finset (Finset Party) :=
    Finset.univ.filter (fun cut : Finset Party => cut.Nonempty ∧ cut ≠ Finset.univ)
  have hvalid_nonempty : validCuts.Nonempty := by
    refine ⟨{Sum.inl ⟨0, hcontrols⟩}, ?_⟩
    simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    intro hEq
    have hmem : (Sum.inr (0 : Fin 2) : Party) ∈ ({Sum.inl ⟨0, hcontrols⟩} : Finset Party) := by
      rw [hEq]; exact Finset.mem_univ _
    simp at hmem
  let red2 (cut : Finset Party) (φ : (i : Party) → Fin 2 × Fin 2 → ℂ) :
      Matrix ((i : {i : Party // i ∈ cut}) → Fin 2 × Fin 2)
        ((i : {i : Party // i ∈ cut}) → Fin 2 × Fin 2) ℂ :=
    let Left2 := (i : {i : Party // i ∈ cut}) → Fin 2 × Fin 2
    let Right2 := (i : {i : Party // i ∉ cut}) → Fin 2 × Fin 2
    let amp (x : Left2) (y : Right2) : ℂ :=
      let basis (i : Party) : Fin 2 × Fin 2 :=
        if h : i ∈ cut then x ⟨i, h⟩ else y ⟨i, h⟩
      let incomingBits := routedQubits (fun i => (basis i).1)
      Finset.univ.prod (fun i : Party => φ i (incomingBits i, (basis i).2))
    fun x z => Finset.univ.sum (fun y : Right2 => amp x y * star (amp z y))
  let ent2 (cut : Finset Party) (φ : (i : Party) → Fin 2 × Fin 2 → ℂ) : ℝ :=
    let Left2 := (i : {i : Party // i ∈ cut}) → Fin 2 × Fin 2
    let _ : ContinuousFunctionalCalculus ℂ (CStarMatrix Left2 Left2 ℂ) IsStarNormal :=
      IsStarNormal.instContinuousFunctionalCalculus
    let _ : ContinuousFunctionalCalculus ℝ (CStarMatrix Left2 Left2 ℂ) IsSelfAdjoint :=
      IsSelfAdjoint.instContinuousFunctionalCalculus
    let rho : CStarMatrix Left2 Left2 ℂ := CStarMatrix.ofMatrix (red2 cut φ);
    -(Matrix.trace (CStarMatrix.ofMatrix.symm (rho * CFC.log rho))).re / Real.log 2
  have hcut_max : ∀ cut ∈ validCuts, ∃ φ₀ ∈ S, ∀ φ ∈ S, ent2 cut φ ≤ ent2 cut φ₀ := by
    intro cut _
    let Left2 := (i : {i : Party // i ∈ cut}) → Fin 2 × Fin 2
    let : ContinuousFunctionalCalculus ℂ (CStarMatrix Left2 Left2 ℂ) IsStarNormal :=
      IsStarNormal.instContinuousFunctionalCalculus
    let : ContinuousFunctionalCalculus ℝ (CStarMatrix Left2 Left2 ℂ) IsSelfAdjoint :=
      IsSelfAdjoint.instContinuousFunctionalCalculus
    have hred_cont : Continuous (red2 cut) := by
      refine continuous_pi (fun x => continuous_pi (fun z => ?_))
      refine continuous_finsetSum _ (fun y _ => ?_)
      refine Continuous.mul ?_ (continuous_star.comp ?_)
      · refine continuous_finsetProd _ (fun i _ => ?_)
        exact (continuous_apply _).comp (continuous_apply i)
      · refine continuous_finsetProd _ (fun i _ => ?_)
        exact (continuous_apply _).comp (continuous_apply i)
    have hred_psd : ∀ φ ∈ S, (red2 cut φ).PosSemidef := by
      intro φ _
      let Left2 := (i : {i : Party // i ∈ cut}) → Fin 2 × Fin 2
      let Right2 := (i : {i : Party // i ∉ cut}) → Fin 2 × Fin 2
      let A : Matrix Left2 Right2 ℂ := fun x y =>
        let basis (i : Party) : Fin 2 × Fin 2 :=
          if h : i ∈ cut then x ⟨i, h⟩ else y ⟨i, h⟩
        let incomingBits := routedQubits (fun i => (basis i).1)
        Finset.univ.prod (fun i : Party => φ i (incomingBits i, (basis i).2))
      have hEq : red2 cut φ = A * A.conjTranspose := by
        ext x z
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl (fun y _ => rfl)
      rw [hEq]
      exact matrix_posSemidef_mul_conjTranspose A
    have hred_tr : ∀ φ ∈ S, Matrix.trace (red2 cut φ) = 1 := by
      intro φ hφ
      let Left2 := (i : {i : Party // i ∈ cut}) → Fin 2 × Fin 2
      let Right2 := (i : {i : Party // i ∉ cut}) → Fin 2 × Fin 2
      let splitEquiv : (Left2 × Right2) ≃ (Party → Fin 2 × Fin 2) :=
        { toFun := fun xy i => if h : i ∈ cut then xy.1 ⟨i, h⟩ else xy.2 ⟨i, h⟩
          invFun := fun f => (fun i => f i.1, fun i => f i.1)
          left_inv := fun xy => by
            rcases xy with ⟨x, y⟩
            apply Prod.ext
            · funext i; simp [i.2]
            · funext i; simp [i.2]
          right_inv := fun f => by
            funext i
            by_cases h : i ∈ cut <;> simp [h] }
      let routeAll : (Party → Fin 2 × Fin 2) ≃ (Party → Fin 2 × Fin 2) :=
        { toFun := fun b i => (routedQubits (fun j => (b j).1) i, (b i).2)
          invFun := fun b i => (routedQubits (fun j => (b j).1) i, (b i).2)
          left_inv := fun b => by
            ext i <;> simp [hrouted_invol]
          right_inv := fun b => by
            ext i <;> simp [hrouted_invol] }
      have htr1 : Matrix.trace (red2 cut φ) =
          Finset.univ.sum (fun xy : Left2 × Right2 =>
            Finset.univ.prod (fun i : Party =>
              star (φ i (routeAll (splitEquiv xy) i)) * φ i (routeAll (splitEquiv xy) i))) := by
        change Finset.univ.sum (fun x : Left2 => red2 cut φ x x) = _
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        simp only [splitEquiv, routeAll, Equiv.coe_fn_mk, star_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun i _ => mul_comm _ _)
      rw [htr1]
      rw [Fintype.sum_equiv (splitEquiv.trans routeAll)
        (fun xy => Finset.univ.prod (fun i : Party =>
          star (φ i (routeAll (splitEquiv xy) i)) * φ i (routeAll (splitEquiv xy) i)))
        (fun b => Finset.univ.prod (fun i : Party => star (φ i (b i)) * φ i (b i)))
        (fun _ => rfl)]
      rw [← Fintype.prod_sum (fun i p => star (φ i p) * φ i p)]
      refine Finset.prod_eq_one (fun i _ => hφ i)
    have hcont : ContinuousOn (ent2 cut) S := by
      let Left2 := (i : {i : Party // i ∈ cut}) → Fin 2 × Fin 2
      have hcfc_cont : ContinuousOn
          (cfc (p := IsSelfAdjoint) (fun x : ℝ => x * Real.log x) :
            CStarMatrix Left2 Left2 ℂ → CStarMatrix Left2 Left2 ℂ)
          {a | IsSelfAdjoint a ∧ spectrum ℝ a ⊆ Set.Icc (0 : ℝ) 1} :=
        continuousOn_cfc (CStarMatrix Left2 Left2 ℂ) isCompact_Icc
          (fun x : ℝ => x * Real.log x) Real.continuous_mul_log.continuousOn
      have hmaps : Set.MapsTo (fun φ => CStarMatrix.ofMatrix (red2 cut φ)) S
          {a | IsSelfAdjoint a ∧ spectrum ℝ a ⊆ Set.Icc (0 : ℝ) 1} := by
        intro φ hφ
        have hpsd := hred_psd φ hφ
        have hA : (red2 cut φ).IsHermitian := hpsd.isHermitian
        refine ⟨hA, ?_⟩
        rw [cstar_spectrum_eq_matrix_spectrum, hA.spectrum_real_eq_range_eigenvalues]
        rintro _ ⟨i, rfl⟩
        refine ⟨hpsd.eigenvalues_nonneg i, ?_⟩
        have hsum_eig : Finset.univ.sum hA.eigenvalues = 1 := by
          have htr := hA.trace_eq_sum_eigenvalues
          rw [hred_tr φ hφ] at htr
          have hre := congrArg Complex.re htr
          simp only [Complex.one_re, Complex.re_sum] at hre
          exact hre.symm
        rw [← hsum_eig]
        exact Finset.single_le_sum (fun j _ => hpsd.eigenvalues_nonneg j) (Finset.mem_univ i)
      have hcomp : ContinuousOn (fun φ =>
          -(Matrix.trace (CStarMatrix.ofMatrix.symm
            (cfc (p := IsSelfAdjoint) (fun x : ℝ => x * Real.log x)
              (CStarMatrix.ofMatrix (red2 cut φ))))).re / Real.log 2) S := by
        have h1 : Continuous (fun φ => CStarMatrix.ofMatrix (red2 cut φ)) :=
          CStarMatrix.ofMatrixL.continuous.comp hred_cont
        have h2 : ContinuousOn (fun φ =>
            cfc (p := IsSelfAdjoint) (fun x : ℝ => x * Real.log x)
              (CStarMatrix.ofMatrix (red2 cut φ))) S :=
          hcfc_cont.comp h1.continuousOn hmaps
        have htr_cont : Continuous (fun M : CStarMatrix Left2 Left2 ℂ =>
            -(Matrix.trace (CStarMatrix.ofMatrix.symm M)).re / Real.log 2) := by
          have htrm : Continuous (fun M : Matrix Left2 Left2 ℂ => Matrix.trace M) := by
            unfold Matrix.trace Matrix.diag
            exact continuous_finsetSum _ (fun i _ => (continuous_apply i).comp (continuous_apply i))
          exact ((Complex.continuous_re.comp (htrm.comp CStarMatrix.ofMatrixL.symm.continuous)).neg).div_const _
        exact htr_cont.comp_continuousOn h2
      refine hcomp.congr (fun φ hφ => ?_)
      have hA : (red2 cut φ).IsHermitian := (hred_psd φ hφ).isHermitian
      simp only [ent2]
      rw [trace_cstar_mul_log_eq_trace_cfc_mul_log (red2 cut φ) hA]
    obtain ⟨φ₀, hφ₀S, hmax⟩ := hS_compact.exists_isMaxOn hS_nonempty hcont
    exact ⟨φ₀, hφ₀S, fun φ hφ => hmax hφ⟩
  choose φ_opt hφ_opt_mem hφ_opt_max using hcut_max
  obtain ⟨cut_best, hcut_best_mem, hcut_best_max⟩ :=
    Finset.exists_max_image validCuts (fun cut => if h : cut ∈ validCuts then ent2 cut (φ_opt cut h) else 0) hvalid_nonempty
  refine ⟨ent2 cut_best (φ_opt cut_best hcut_best_mem), ?_, ?_⟩
  · have hvc := Finset.mem_filter.mp hcut_best_mem
    refine ⟨cut_best, fun _ => 2, φ_opt cut_best hcut_best_mem, hvc.2.1, hvc.2.2,
      fun _ => Nat.zero_lt_two, hφ_opt_mem cut_best hcut_best_mem, rfl⟩
  · rintro value ⟨cut, auxDim, ψ, hcut_ne, hcut_univ, haux_pos, hψ_norm, rfl⟩
    have hcut_mem : cut ∈ validCuts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut_ne, hcut_univ⟩
    have hsch := fun i : Party => fredkin_schmidt_2 (ψ i) (hψ_norm i)
    choose φ U hφ_norm hU_rep hU_proj using hsch
    let Left := (i : {i : Party // i ∈ cut}) → Fin 2 × Fin (auxDim i.1)
    let Right := (i : {i : Party // i ∉ cut}) → Fin 2 × Fin (auxDim i.1)
    let Left2 := (i : {i : Party // i ∈ cut}) → Fin 2 × Fin 2
    let Right2 := (i : {i : Party // i ∉ cut}) → Fin 2 × Fin 2
    let ampψ (x : Left) (y : Right) : ℂ :=
      let basis (i : Party) : Fin 2 × Fin (auxDim i) :=
        if h : i ∈ cut then x ⟨i, h⟩ else y ⟨i, h⟩
      let incomingBits := routedQubits (fun i => (basis i).1)
      Finset.univ.prod (fun i : Party => ψ i (incomingBits i, (basis i).2))
    let redψ : Matrix Left Left ℂ := fun x z =>
      Finset.univ.sum (fun y : Right => ampψ x y * star (ampψ z y))
    let UL : Matrix Left Left2 ℂ := Matrix.of fun x x' =>
      Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
        if (x i).1 = (x' i).1 then U i.1 (x i).2 (x' i).2 else 0)
    have hredψ_eq : redψ = UL * red2 cut φ * UL.conjTranspose := by
      ext x z
      let bL (x : Left) (i : {i : Party // i ∈ cut}) : Fin 2 := (x i).1
      let bL2 (x' : Left2) (i : {i : Party // i ∈ cut}) : Fin 2 := (x' i).1
      have hR_sum : ∀ (x' z' : Left2),
          (∀ i, (x' i).1 = (x i).1) → (∀ i, (z' i).1 = (z i).1) →
          Finset.univ.sum (fun y : Right =>
            (Finset.univ.prod (fun i : {i : Party // i ∉ cut} =>
              let bits : Party → Fin 2 := fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1
              let bits' : Party → Fin 2 := fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1
              ψ i.1 (routedQubits bits i.1, (y i).2) * star (ψ i.1 (routedQubits bits' i.1, (y i).2))))) =
          Finset.univ.sum (fun y : Right2 =>
            (Finset.univ.prod (fun i : {i : Party // i ∉ cut} =>
              let bits : Party → Fin 2 := fun j => if h : j ∈ cut then (x' ⟨j, h⟩).1 else (y ⟨j, h⟩).1
              let bits' : Party → Fin 2 := fun j => if h : j ∈ cut then (z' ⟨j, h⟩).1 else (y ⟨j, h⟩).1
              φ i.1 (routedQubits bits i.1, (y i).2) * star (φ i.1 (routedQubits bits' i.1, (y i).2))))) := by
        intro x' z' hx' hz'
        let eR : Right ≃ (((i : {i : Party // i ∉ cut}) → Fin 2) ×
            ((i : {i : Party // i ∉ cut}) → Fin (auxDim i.1))) :=
          piProdEquiv
        let eR2 : Right2 ≃ (((i : {i : Party // i ∉ cut}) → Fin 2) ×
            ((i : {i : Party // i ∉ cut}) → Fin 2)) :=
          piProdEquiv
        rw [← Equiv.sum_comp eR.symm, ← Equiv.sum_comp eR2.symm]
        dsimp only [eR, eR2, piProdEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        dsimp only
        refine Finset.sum_congr rfl (fun bR _ => ?_)
        rw [← Fintype.prod_sum (fun (i : {i : Party // i ∉ cut}) (a : Fin (auxDim i.1)) =>
          ψ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else bR ⟨j, h⟩) i.1, a) *
            star (ψ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else bR ⟨j, h⟩) i.1, a)))]
        rw [← Fintype.prod_sum (fun (i : {i : Party // i ∉ cut}) (a : Fin 2) =>
          φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x' ⟨j, h⟩).1 else bR ⟨j, h⟩) i.1, a) *
            star (φ i.1 (routedQubits (fun j => if h : j ∈ cut then (z' ⟨j, h⟩).1 else bR ⟨j, h⟩) i.1, a)))]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have hbits : (fun j : Party => if h : j ∈ cut then (x' ⟨j, h⟩).1 else bR ⟨j, h⟩) =
            (fun j : Party => if h : j ∈ cut then (x ⟨j, h⟩).1 else bR ⟨j, h⟩) := by
          ext j; by_cases h : j ∈ cut <;> simp [h, hx']
        have hbits' : (fun j : Party => if h : j ∈ cut then (z' ⟨j, h⟩).1 else bR ⟨j, h⟩) =
            (fun j : Party => if h : j ∈ cut then (z ⟨j, h⟩).1 else bR ⟨j, h⟩) := by
          ext j; by_cases h : j ∈ cut <;> simp [h, hz']
        rw [hbits, hbits']
        exact fredkin_inner_eq (ψ i.1) (φ i.1) (U i.1) (hU_rep i.1) (hU_proj i.1) _ _
      -- Expand RHS = ∑ x', ∑ z', UL x x' * red2 cut φ x' z' * star (UL z z')
      let mkL2 (b : {i : Party // i ∈ cut} → Fin 2) (a : {i : Party // i ∈ cut} → Fin 2) : Left2 :=
        fun i => (b i, a i)
      have hUL_sum : ∀ (w : Left) (f : Left2 → ℂ),
          Finset.univ.sum (fun x' : Left2 => UL w x' * f x') =
            Finset.univ.sum (fun a' : {i : Party // i ∈ cut} → Fin 2 =>
              (Finset.univ.prod (fun i : {i : Party // i ∈ cut} => U i.1 (w i).2 (a' i))) *
                f (mkL2 (fun i => (w i).1) a')) := by
        intro w f
        let eL2 : Left2 ≃ (((i : {i : Party // i ∈ cut}) → Fin 2) ×
            ((i : {i : Party // i ∈ cut}) → Fin 2)) := piProdEquiv
        rw [← Equiv.sum_comp eL2.symm]
        dsimp only [eL2, piProdEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (fun i => (w i).1)]
        · refine Finset.sum_congr rfl (fun a' _ => ?_)
          simp [UL, mkL2]
        · intro b _ hb
          refine Finset.sum_eq_zero (fun a' _ => ?_)
          have hex : ∃ i, (w i).1 ≠ b i := by
            by_contra hall
            push Not at hall
            exact hb (funext fun i => (hall i).symm)
          rcases hex with ⟨i0, hi0⟩
          have hprod0 : UL w (fun i => (b i, a' i)) = 0 := by
            simp only [UL, Matrix.of_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
          rw [hprod0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hUL_sum_star : ∀ (w : Left) (f : Left2 → ℂ),
          Finset.univ.sum (fun z' : Left2 => f z' * star (UL w z')) =
            Finset.univ.sum (fun c' : {i : Party // i ∈ cut} → Fin 2 =>
              f (mkL2 (fun i => (w i).1) c') *
                Finset.univ.prod (fun i : {i : Party // i ∈ cut} => star (U i.1 (w i).2 (c' i)))) := by
        intro w f
        have h := hUL_sum w (fun z' => star (f z'))
        have hst := congrArg star h
        simp only [star_sum, star_mul, star_star, star_prod] at hst
        simpa only [mul_comm] using hst
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [hUL_sum_star z]
      trans Finset.univ.sum (fun c' : {i : Party // i ∈ cut} → Fin 2 =>
        Finset.univ.sum (fun a' : {i : Party // i ∈ cut} → Fin 2 =>
          (Finset.univ.prod (fun i : {i : Party // i ∈ cut} => U i.1 (x i).2 (a' i))) *
            red2 cut φ (mkL2 (fun i => (x i).1) a') (mkL2 (fun i => (z i).1) c') *
            Finset.univ.prod (fun i : {i : Party // i ∈ cut} => star (U i.1 (z i).2 (c' i)))))
      · -- Now compare LHS (redψ x z) with the RHS double sum over a', c'
        symm
        simp only [red2]
        -- Move sum over y : Right2 to the outside
        have hswap : ∀ (a' c' : {i : Party // i ∈ cut} → Fin 2),
            (Finset.univ.prod (fun i : {i : Party // i ∈ cut} => U i.1 (x i).2 (a' i))) *
              (Finset.univ.sum (fun y : Right2 =>
                (Finset.univ.prod (fun i : Party =>
                  φ i (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i,
                    if h : i ∈ cut then a' ⟨i, h⟩ else (y ⟨i, h⟩).2))) *
                star (Finset.univ.prod (fun i : Party =>
                  φ i (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i,
                    if h : i ∈ cut then c' ⟨i, h⟩ else (y ⟨i, h⟩).2))))) *
              (Finset.univ.prod (fun i : {i : Party // i ∈ cut} => star (U i.1 (z i).2 (c' i)))) =
            Finset.univ.sum (fun y : Right2 =>
              (Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
                U i.1 (x i).2 (a' i) *
                  φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, a' i))) *
              (Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
                star (U i.1 (z i).2 (c' i)) *
                  star (φ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, c' i)))) *
              (Finset.univ.prod (fun i : {i : Party // i ∉ cut} =>
                φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (y i).2) *
                  star (φ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (y i).2))))) := by
          intro a' c'
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          have hsplit : ∀ (g : Party → ℂ),
              Finset.univ.prod g =
                (Finset.univ.prod (fun i : {i : Party // i ∈ cut} => g i.1)) *
                (Finset.univ.prod (fun i : {i : Party // i ∉ cut} => g i.1)) := by
            intro g
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Party => i ∈ cut) g]
            congr 1
            · exact Finset.prod_subtype (Finset.univ.filter (fun i : Party => i ∈ cut)) (p := fun i => i ∈ cut) (fun _ => by simp) g
            · exact Finset.prod_subtype (Finset.univ.filter (fun i : Party => i ∉ cut)) (p := fun i => i ∉ cut) (fun _ => by simp) g
          rw [hsplit, hsplit, star_mul, star_prod, star_prod]
          have hin : ∀ (i : {i : Party // i ∈ cut}), i.1 ∈ cut := fun i => i.2
          have hnot : ∀ (i : {i : Party // i ∉ cut}), ¬ i.1 ∈ cut := fun i => i.2
          simp only [hin, hnot, ↓reduceDIte, Subtype.coe_eta]
          simp only [Finset.prod_mul_distrib]
          ring
        have hLHS_eq :
            Finset.univ.sum (fun c' : {i : Party // i ∈ cut} → Fin 2 =>
              Finset.univ.sum (fun a' : {i : Party // i ∈ cut} → Fin 2 =>
                (Finset.univ.prod (fun i : {i : Party // i ∈ cut} => U i.1 (x i).2 (a' i))) *
                  red2 cut φ (mkL2 (fun i => (x i).1) a') (mkL2 (fun i => (z i).1) c') *
                  Finset.univ.prod (fun i : {i : Party // i ∈ cut} => star (U i.1 (z i).2 (c' i))))) =
            Finset.univ.sum (fun y : Right2 =>
              (Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
                ψ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (x i).2))) *
              (Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
                star (ψ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (z i).2)))) *
              (Finset.univ.prod (fun i : {i : Party // i ∉ cut} =>
                φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (y i).2) *
                  star (φ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (y i).2))))) := by
          simp only [red2, mkL2]
          have h1 : ∀ (c' a' : {i : Party // i ∈ cut} → Fin 2),
              (Finset.univ.prod fun i : {i : Party // i ∈ cut} => U i.1 (x i).2 (a' i)) *
                (Finset.univ.sum fun y : Right2 =>
                  (Finset.univ.prod fun i : Party =>
                    φ i (routedQubits (fun j => (if h : j ∈ cut then ((x ⟨j, h⟩).1, a' ⟨j, h⟩) else y ⟨j, h⟩).1) i,
                      (if h : i ∈ cut then ((x ⟨i, h⟩).1, a' ⟨i, h⟩) else y ⟨i, h⟩).2)) *
                  star (Finset.univ.prod fun i : Party =>
                    φ i (routedQubits (fun j => (if h : j ∈ cut then ((z ⟨j, h⟩).1, c' ⟨j, h⟩) else y ⟨j, h⟩).1) i,
                      (if h : i ∈ cut then ((z ⟨i, h⟩).1, c' ⟨i, h⟩) else y ⟨i, h⟩).2))) *
                (Finset.univ.prod fun i : {i : Party // i ∈ cut} => star (U i.1 (z i).2 (c' i))) =
              Finset.univ.sum (fun y : Right2 =>
                (Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
                  U i.1 (x i).2 (a' i) *
                    φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, a' i))) *
                (Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
                  star (U i.1 (z i).2 (c' i)) *
                    star (φ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, c' i)))) *
                (Finset.univ.prod (fun i : {i : Party // i ∉ cut} =>
                  φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (y i).2) *
                    star (φ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (y i).2))))) := by
            intro c' a'
            have hsimp1 : ∀ (y : Right2),
                (fun j : Party => (if h : j ∈ cut then ((x ⟨j, h⟩).1, a' ⟨j, h⟩) else y ⟨j, h⟩).1) =
                (fun j : Party => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1) := by
              intro y; ext j; by_cases h : j ∈ cut <;> simp [h]
            have hsimp2 : ∀ (y : Right2),
                (fun j : Party => (if h : j ∈ cut then ((z ⟨j, h⟩).1, c' ⟨j, h⟩) else y ⟨j, h⟩).1) =
                (fun j : Party => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) := by
              intro y; ext j; by_cases h : j ∈ cut <;> simp [h]
            have hsimp3 : ∀ (y : Right2) (i : Party),
                (if h : i ∈ cut then ((x ⟨i, h⟩).1, a' ⟨i, h⟩) else y ⟨i, h⟩).2 =
                (if h : i ∈ cut then a' ⟨i, h⟩ else (y ⟨i, h⟩).2) := by
              intro y i; by_cases h : i ∈ cut <;> simp [h]
            have hsimp4 : ∀ (y : Right2) (i : Party),
                (if h : i ∈ cut then ((z ⟨i, h⟩).1, c' ⟨i, h⟩) else y ⟨i, h⟩).2 =
                (if h : i ∈ cut then c' ⟨i, h⟩ else (y ⟨i, h⟩).2) := by
              intro y i; by_cases h : i ∈ cut <;> simp [h]
            simp only [hsimp1, hsimp2, hsimp3, hsimp4]
            exact hswap a' c'
          have h1sum :
              Finset.univ.sum (fun c' : {i : Party // i ∈ cut} → Fin 2 =>
                Finset.univ.sum (fun a' : {i : Party // i ∈ cut} → Fin 2 =>
                  (Finset.univ.prod fun i : {i : Party // i ∈ cut} => U i.1 (x i).2 (a' i)) *
                    (Finset.univ.sum fun y : Right2 =>
                      (Finset.univ.prod fun i : Party =>
                        φ i (routedQubits (fun j => (if h : j ∈ cut then ((x ⟨j, h⟩).1, a' ⟨j, h⟩) else y ⟨j, h⟩).1) i,
                          (if h : i ∈ cut then ((x ⟨i, h⟩).1, a' ⟨i, h⟩) else y ⟨i, h⟩).2)) *
                      star (Finset.univ.prod fun i : Party =>
                        φ i (routedQubits (fun j => (if h : j ∈ cut then ((z ⟨j, h⟩).1, c' ⟨j, h⟩) else y ⟨j, h⟩).1) i,
                          (if h : i ∈ cut then ((z ⟨i, h⟩).1, c' ⟨i, h⟩) else y ⟨i, h⟩).2))) *
                    (Finset.univ.prod fun i : {i : Party // i ∈ cut} => star (U i.1 (z i).2 (c' i))))) =
              Finset.univ.sum (fun c' : {i : Party // i ∈ cut} → Fin 2 =>
                Finset.univ.sum (fun a' : {i : Party // i ∈ cut} → Fin 2 =>
                  Finset.univ.sum (fun y : Right2 =>
                    (Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
                      U i.1 (x i).2 (a' i) *
                        φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, a' i))) *
                    (Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
                      star (U i.1 (z i).2 (c' i)) *
                        star (φ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, c' i)))) *
                    (Finset.univ.prod (fun i : {i : Party // i ∉ cut} =>
                      φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (y i).2) *
                        star (φ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (y i).2))))))) :=
            Finset.sum_congr rfl (fun c' _ => Finset.sum_congr rfl (fun a' _ => h1 c' a'))
          rw [h1sum]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext a'
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          have hfactor :
              Finset.univ.sum (fun c' : {i : Party // i ∈ cut} → Fin 2 =>
                Finset.univ.sum (fun a' : {i : Party // i ∈ cut} → Fin 2 =>
                  (Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
                    U i.1 (x i).2 (a' i) *
                      φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, a' i))) *
                  (Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
                    star (U i.1 (z i).2 (c' i)) *
                      star (φ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, c' i)))) *
                  (Finset.univ.prod (fun i : {i : Party // i ∉ cut} =>
                    φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (y i).2) *
                      star (φ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (y i).2)))))) =
              (Finset.univ.sum (fun a' : {i : Party // i ∈ cut} → Fin 2 =>
                Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
                  U i.1 (x i).2 (a' i) *
                    φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, a' i)))) *
              (Finset.univ.sum (fun c' : {i : Party // i ∈ cut} → Fin 2 =>
                Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
                  star (U i.1 (z i).2 (c' i)) *
                    star (φ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, c' i))))) *
              (Finset.univ.prod (fun i : {i : Party // i ∉ cut} =>
                φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (y i).2) *
                  star (φ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (y i).2)))) := by
            simp only [← Finset.sum_mul]
            congr 1
            rw [← Finset.mul_sum]
          rw [Finset.sum_comm, hfactor]
          rw [← Fintype.prod_sum (fun (i : {i : Party // i ∈ cut}) (c : Fin 2) =>
            U i.1 (x i).2 c *
              φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, c))]
          rw [← Fintype.prod_sum (fun (i : {i : Party // i ∈ cut}) (c : Fin 2) =>
            star (U i.1 (z i).2 c) *
              star (φ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, c)))]
          congr 2
          · refine Finset.prod_congr rfl (fun i _ => (hU_rep i.1 _ _).symm)
          · refine Finset.prod_congr rfl (fun i _ => ?_)
            have hst := congrArg star (hU_rep i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1) (z i).2)
            rw [star_sum] at hst
            rw [hst]
            refine Finset.sum_congr rfl (fun c _ => by rw [star_mul, mul_comm])
        rw [hLHS_eq]
        -- Now match with redψ x z by splitting y : Right into physical bits bR and ancilla bits aR!
        let eR : Right ≃ (((i : {i : Party // i ∉ cut}) → Fin 2) ×
            ((i : {i : Party // i ∉ cut}) → Fin (auxDim i.1))) := piProdEquiv
        let eR2 : Right2 ≃ (((i : {i : Party // i ∉ cut}) → Fin 2) ×
            ((i : {i : Party // i ∉ cut}) → Fin 2)) := piProdEquiv
        rw [← Equiv.sum_comp eR2.symm]
        dsimp only [eR2, piProdEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
        rw [Fintype.sum_prod_type]
        have hredψ_split : redψ x z =
            Finset.univ.sum (fun bR : {i : Party // i ∉ cut} → Fin 2 =>
              (Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
                ψ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else bR ⟨j, h⟩) i.1, (x i).2))) *
              (Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
                star (ψ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else bR ⟨j, h⟩) i.1, (z i).2)))) *
              Finset.univ.sum (fun aR : (k : {i : Party // i ∉ cut}) → Fin (auxDim k.1) =>
                Finset.univ.prod (fun i : {i : Party // i ∉ cut} =>
                  ψ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else bR ⟨j, h⟩) i.1, aR i) *
                    star (ψ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else bR ⟨j, h⟩) i.1, aR i))))) := by
          simp only [redψ, ampψ]
          rw [← Equiv.sum_comp eR.symm]
          dsimp only [eR, piProdEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun bR _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun aR _ => ?_)
          dsimp only
          have hb1 : (fun j : Party => (if h : j ∈ cut then (x ⟨j, h⟩ : Fin 2 × Fin (auxDim j)) else ((bR ⟨j, h⟩, aR ⟨j, h⟩) : Fin 2 × Fin (auxDim j))).1) =
              (fun j : Party => if h : j ∈ cut then (x ⟨j, h⟩).1 else bR ⟨j, h⟩) := by
            funext j; by_cases h : j ∈ cut <;> simp [h]
          have hb2 : (fun j : Party => (if h : j ∈ cut then (z ⟨j, h⟩ : Fin 2 × Fin (auxDim j)) else ((bR ⟨j, h⟩, aR ⟨j, h⟩) : Fin 2 × Fin (auxDim j))).1) =
              (fun j : Party => if h : j ∈ cut then (z ⟨j, h⟩).1 else bR ⟨j, h⟩) := by
            funext j; by_cases h : j ∈ cut <;> simp [h]
          have ha1 : ∀ i : Party, (if h : i ∈ cut then (x ⟨i, h⟩ : Fin 2 × Fin (auxDim i)) else ((bR ⟨i, h⟩, aR ⟨i, h⟩) : Fin 2 × Fin (auxDim i))).2 =
              if h : i ∈ cut then (x ⟨i, h⟩).2 else aR ⟨i, h⟩ := by
            intro i; by_cases h : i ∈ cut <;> simp [h]
          have ha2 : ∀ i : Party, (if h : i ∈ cut then (z ⟨i, h⟩ : Fin 2 × Fin (auxDim i)) else ((bR ⟨i, h⟩, aR ⟨i, h⟩) : Fin 2 × Fin (auxDim i))).2 =
              if h : i ∈ cut then (z ⟨i, h⟩).2 else aR ⟨i, h⟩ := by
            intro i; by_cases h : i ∈ cut <;> simp [h]
          simp only [hb1, hb2, ha1, ha2]
          have hsplit : ∀ (g : Party → ℂ),
              Finset.univ.prod g =
                (Finset.univ.prod (fun i : {i : Party // i ∈ cut} => g i.1)) *
                (Finset.univ.prod (fun i : {i : Party // i ∉ cut} => g i.1)) := by
            intro g
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Party => i ∈ cut) g]
            congr 1
            · exact Finset.prod_subtype (Finset.univ.filter (fun i : Party => i ∈ cut)) (p := fun i => i ∈ cut) (fun _ => by simp) g
            · exact Finset.prod_subtype (Finset.univ.filter (fun i : Party => i ∉ cut)) (p := fun i => i ∉ cut) (fun _ => by simp) g
          rw [hsplit, hsplit, star_mul, star_prod, star_prod]
          have hin : ∀ (i : {i : Party // i ∈ cut}), i.1 ∈ cut := fun i => i.2
          have hnot : ∀ (i : {i : Party // i ∉ cut}), ¬ i.1 ∈ cut := fun i => i.2
          simp only [hin, hnot, ↓reduceDIte, Subtype.coe_eta, Finset.prod_mul_distrib]
          ring
        rw [hredψ_split]
        refine Finset.sum_congr rfl (fun bR _ => ?_)
        dsimp only
        rw [← Finset.mul_sum]
        congr 1
        rw [← Fintype.prod_sum (fun (i : {i : Party // i ∉ cut}) (a : Fin 2) =>
          φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else bR ⟨j, h⟩) i.1, a) *
            star (φ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else bR ⟨j, h⟩) i.1, a)))]
        rw [← Fintype.prod_sum (fun (i : {i : Party // i ∉ cut}) (a : Fin (auxDim i.1)) =>
          ψ i.1 (routedQubits (fun j => if h : j ∈ cut then (x ⟨j, h⟩).1 else bR ⟨j, h⟩) i.1, a) *
            star (ψ i.1 (routedQubits (fun j => if h : j ∈ cut then (z ⟨j, h⟩).1 else bR ⟨j, h⟩) i.1, a)))]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        exact (fredkin_inner_eq (ψ i.1) (φ i.1) (U i.1) (hU_rep i.1) (hU_proj i.1) _ _).symm
      · refine Finset.sum_congr rfl (fun c' _ => ?_)
        rw [hUL_sum x (fun x' => red2 cut φ x' (mkL2 (fun i => (z i).1) c'))]
        rw [Finset.sum_mul]
    have hUL_proj : UL.conjTranspose * UL * red2 cut φ = red2 cut φ := by
      ext x' z'
      rw [Matrix.mul_apply]
      have hUU_entry : ∀ w : Left2,
          (UL.conjTranspose * UL) x' w =
            Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
              if (x' i).1 = (w i).1 then ((U i.1).conjTranspose * U i.1) (x' i).2 (w i).2 else 0) := by
        intro w
        rw [Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply, UL, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
        rw [← Fintype.prod_sum (fun (i : {i : Party // i ∈ cut}) (p : Fin 2 × Fin (auxDim i.1)) =>
          star (if p.1 = (x' i).1 then U i.1 p.2 (x' i).2 else 0) *
            if p.1 = (w i).1 then U i.1 p.2 (w i).2 else 0)]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [Fintype.sum_prod_type]
        by_cases hxw : (x' i).1 = (w i).1
        · rw [if_pos hxw]
          rw [Finset.sum_eq_single (x' i).1]
          · simp only [hxw, ↓reduceIte]
            rw [Matrix.mul_apply]
            rfl
          · intro b _ hb
            refine Finset.sum_eq_zero (fun a _ => by simp [hb])
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hxw]
          refine Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun a _ => ?_))
          by_cases hb : b = (x' i).1
          · subst hb; simp [hxw]
          · simp [hb]
      simp only [hUU_entry]
      let eL2 : Left2 ≃ (((i : {i : Party // i ∈ cut}) → Fin 2) ×
          ((i : {i : Party // i ∈ cut}) → Fin 2)) := piProdEquiv
      let mkL2 (b a : {i : Party // i ∈ cut} → Fin 2) : Left2 := fun i => (b i, a i)
      rw [← Equiv.sum_comp eL2.symm]
      dsimp only [eL2, piProdEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (fun i => (x' i).1)]
      · simp only [↓reduceIte, red2, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hsplit : ∀ (a' : {i : Party // i ∈ cut} → Fin 2),
            Finset.univ.prod (fun i : Party =>
              φ i (routedQubits (fun j => (if h : j ∈ cut then ((x' ⟨j, h⟩).1, a' ⟨j, h⟩) else y ⟨j, h⟩).1) i,
                (if h : i ∈ cut then ((x' ⟨i, h⟩).1, a' ⟨i, h⟩) else y ⟨i, h⟩).2)) =
            (Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
              φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x' ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, a' i))) *
            (Finset.univ.prod (fun i : {i : Party // i ∉ cut} =>
              φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x' ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (y i).2))) := by
          intro a'
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Party => i ∈ cut)]
          congr 1
          · rw [Finset.prod_subtype (Finset.univ.filter (fun i : Party => i ∈ cut)) (p := fun i => i ∈ cut) (fun _ => by simp)]
            refine Finset.prod_congr rfl (fun i _ => ?_)
            have h1 : (fun j : Party => (if h : j ∈ cut then ((x' ⟨j, h⟩).1, a' ⟨j, h⟩) else y ⟨j, h⟩).1) =
                (fun j : Party => if h : j ∈ cut then (x' ⟨j, h⟩).1 else (y ⟨j, h⟩).1) := by
              ext j; by_cases h : j ∈ cut <;> simp [h]
            simp [h1, i.2]
          · rw [Finset.prod_subtype (Finset.univ.filter (fun i : Party => i ∉ cut)) (p := fun i => i ∉ cut) (fun _ => by simp)]
            refine Finset.prod_congr rfl (fun i _ => ?_)
            have h1 : (fun j : Party => (if h : j ∈ cut then ((x' ⟨j, h⟩).1, a' ⟨j, h⟩) else y ⟨j, h⟩).1) =
                (fun j : Party => if h : j ∈ cut then (x' ⟨j, h⟩).1 else (y ⟨j, h⟩).1) := by
              ext j; by_cases h : j ∈ cut <;> simp [h]
            have hni : ¬ i.1 ∈ cut := i.2
            simp [h1, hni]
        simp only [hsplit]
        have hpull : Finset.univ.sum (fun a' : {i : Party // i ∈ cut} → Fin 2 =>
            (Finset.univ.prod (fun i : {i : Party // i ∈ cut} => ((U i.1).conjTranspose * U i.1) (x' i).2 (a' i))) *
            ((Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
              φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x' ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, a' i))) *
            (Finset.univ.prod (fun i : {i : Party // i ∉ cut} =>
              φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x' ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (y i).2))) *
            star (Finset.univ.prod fun i : Party =>
              φ i (routedQubits (fun j => (if h : j ∈ cut then z' ⟨j, h⟩ else y ⟨j, h⟩).1) i,
                (if h : i ∈ cut then z' ⟨i, h⟩ else y ⟨i, h⟩).2)))) =
            (Finset.univ.sum (fun a' : {i : Party // i ∈ cut} → Fin 2 =>
              Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
                ((U i.1).conjTranspose * U i.1) (x' i).2 (a' i) *
                  φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x' ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, a' i)))) *
            ((Finset.univ.prod (fun i : {i : Party // i ∉ cut} =>
              φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x' ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (y i).2))) *
            star (Finset.univ.prod fun i : Party =>
              φ i (routedQubits (fun j => (if h : j ∈ cut then z' ⟨j, h⟩ else y ⟨j, h⟩).1) i,
                (if h : i ∈ cut then z' ⟨i, h⟩ else y ⟨i, h⟩).2))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a' _ => ?_)
          rw [Finset.prod_mul_distrib]
          ring
        rw [hpull]
        rw [← Fintype.prod_sum (fun (i : {i : Party // i ∈ cut}) (c' : Fin 2) =>
          ((U i.1).conjTranspose * U i.1) (x' i).2 c' *
            φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x' ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, c'))]
        have hproj : Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
            Finset.univ.sum (fun c' : Fin 2 =>
              ((U i.1).conjTranspose * U i.1) (x' i).2 c' *
                φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x' ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, c'))) =
            Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
              φ i.1 (routedQubits (fun j => if h : j ∈ cut then (x' ⟨j, h⟩).1 else (y ⟨j, h⟩).1) i.1, (x' i).2)) :=
          Finset.prod_congr rfl (fun i _ => hU_proj i.1 _ _)
        rw [hproj, ← mul_assoc]
        congr 1
        symm
        simpa [Subtype.coe_eta] using hsplit (fun i => (x' i).2)
      · intro b _ hb
        refine Finset.sum_eq_zero (fun a' _ => ?_)
        have hex : ∃ i, (x' i).1 ≠ b i := by
          by_contra hall
          push Not at hall
          exact hb (funext fun i => (hall i).symm)
        rcases hex with ⟨i0, hi0⟩
        have hprod0 : (Finset.univ.prod (fun i : {i : Party // i ∈ cut} =>
            if (x' i).1 = b i then ((U i.1).conjTranspose * U i.1) (x' i).2 (a' i) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
        rw [hprod0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hredψ_herm : redψ.IsHermitian := by
      let A : Matrix Left Right ℂ := fun x y => ampψ x y
      have hEq : redψ = A * A.conjTranspose := by
        ext x z; rw [Matrix.mul_apply]; refine Finset.sum_congr rfl (fun y _ => rfl)
      rw [hEq]
      exact (matrix_posSemidef_mul_conjTranspose A).isHermitian
    have hredφ_herm : (red2 cut φ).IsHermitian := by
      let A : Matrix Left2 Right2 ℂ := fun x y =>
        let basis (i : Party) : Fin 2 × Fin 2 := if h : i ∈ cut then x ⟨i, h⟩ else y ⟨i, h⟩
        Finset.univ.prod (fun i : Party => φ i (routedQubits (fun j => (basis j).1) i, (basis i).2))
      have hEq : red2 cut φ = A * A.conjTranspose := by
        ext x z; rw [Matrix.mul_apply]; refine Finset.sum_congr rfl (fun y _ => rfl)
      rw [hEq]
      exact (matrix_posSemidef_mul_conjTranspose A).isHermitian
    have heq_val : -(Matrix.trace (CStarMatrix.ofMatrix.symm
        (CStarMatrix.ofMatrix redψ * CFC.log (CStarMatrix.ofMatrix redψ)))).re / Real.log 2 =
        ent2 cut φ := by
      let : ContinuousFunctionalCalculus ℂ (CStarMatrix Left Left ℂ) IsStarNormal :=
        IsStarNormal.instContinuousFunctionalCalculus
      let : ContinuousFunctionalCalculus ℝ (CStarMatrix Left Left ℂ) IsSelfAdjoint :=
        IsSelfAdjoint.instContinuousFunctionalCalculus
      let : ContinuousFunctionalCalculus ℂ (CStarMatrix Left2 Left2 ℂ) IsStarNormal :=
        IsStarNormal.instContinuousFunctionalCalculus
      let : ContinuousFunctionalCalculus ℝ (CStarMatrix Left2 Left2 ℂ) IsSelfAdjoint :=
        IsSelfAdjoint.instContinuousFunctionalCalculus
      simp only [ent2]
      congr 2
      rw [trace_cstar_mul_log_eq_sum_eigenvalues redψ hredψ_herm,
        trace_cstar_mul_log_eq_sum_eigenvalues (red2 cut φ) hredφ_herm]
      exact sum_eigenvalues_eq_of_conj redψ hredψ_herm (red2 cut φ) hredφ_herm UL
        hredψ_eq hUL_proj (fun x => x * Real.log x) (by simp)
    rw [heq_val]
    have hle1 : ent2 cut φ ≤ ent2 cut (φ_opt cut hcut_mem) := hφ_opt_max cut hcut_mem φ hφ_norm
    have hle2 : ent2 cut (φ_opt cut hcut_mem) ≤ ent2 cut_best (φ_opt cut_best hcut_best_mem) := by
      have hm := hcut_best_max cut hcut_mem
      simpa [hcut_mem, hcut_best_mem] using hm
    exact le_trans hle1 hle2

theorem wishpool_solution : wishpool_target_prop := by
  classical
  refine ⟨fun k => if h : 2 < k then
    Classical.choose (fredkin_exists_max_for_controls (k - 2) (by omega)) else 0, ?_⟩
  intro controls hcontrols
  have hgt : 2 < controls + 2 := by omega
  have hsub : controls + 2 - 2 = controls := by omega
  have hspec := Classical.choose_spec (fredkin_exists_max_for_controls controls hcontrols)
  have hval : (if h : 2 < controls + 2 then
      Classical.choose (fredkin_exists_max_for_controls (controls + 2 - 2) (by omega)) else 0) =
      Classical.choose (fredkin_exists_max_for_controls controls hcontrols) := by
    simp only [hgt, ↓reduceDIte]
  dsimp only
  rw [hval]
  exact hspec
