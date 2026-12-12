import Mathlib

open Matrix
open scoped BigOperators ComplexOrder CStarAlgebra Matrix MatrixOrder

def wishpool_target_prop : Prop :=
  ∃ answer : ℕ → ℝ, ∀ controls : ℕ, 0 < controls →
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
            -- The controlled swap is its own inverse on the physical basis.
            let incomingBits := routedQubits (fun i => (basis i).1)
            ∏ i : Party, ψ i (incomingBits i, (basis i).2)
          let reduced : Matrix Left Left ℂ := fun x z =>
            ∑ y : Right, amplitude x y * star (amplitude z y)
          let rho := CStarMatrix.ofMatrix reduced
          cut.Nonempty ∧ cut ≠ Finset.univ ∧
          (∀ i, 0 < auxDim i) ∧ (∀ i, star (ψ i) ⬝ᵥ ψ i = 1) ∧
          value = -(Matrix.trace (rho * CFC.log rho)).re / Real.log 2 }
    answer (controls + 2) ∈ values ∧
      ∀ value ∈ values, value ≤ answer (controls + 2)
