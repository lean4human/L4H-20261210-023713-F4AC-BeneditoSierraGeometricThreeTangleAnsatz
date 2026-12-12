-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.Entanglement.ThreeQubitGeometricTangleRefutation

open D5.S3.Quantum.Entanglement
open D5.S3.Quantum.Information

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply ThreeQubitGeometricTangleRefutation.result
  obtain ⟨F, hF, hall⟩ := h
  refine ⟨F, hF, ?_⟩
  intro ψ hc hg ht
  let s : BeneditoSierra.CanonicalState :=
    ⟨ψ.lambda0, ψ.lambda1, ψ.lambda2, ψ.lambda3, ψ.lambda4, ψ.phi⟩
  have hρ : BeneditoSierra.jointDensity s =
      ThreeQubitGeometricTangleRefutation.jointDensity ψ := rfl
  have hA : BeneditoSierra.rhoA s = ThreeQubitGeometricTangleRefutation.rhoA ψ := by
    ext i j : 1
    simp [BeneditoSierra.rhoA, ThreeQubitGeometricTangleRefutation.rhoA, hρ,
      BeneditoSierra.partialTraceRight, PartialTraceMutualInformation.partialTraceRight,
      Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring
  have hB : BeneditoSierra.rhoB s = ThreeQubitGeometricTangleRefutation.rhoB ψ := by
    ext i j : 1
    simp [BeneditoSierra.rhoB, ThreeQubitGeometricTangleRefutation.rhoB, hρ,
      BeneditoSierra.partialTraceRight, PartialTraceMutualInformation.partialTraceRight,
      BeneditoSierra.partialTraceLeft, PartialTraceMutualInformation.partialTraceLeft,
      Matrix.sum_apply, Fin.sum_univ_two] <;> ring
  have hC : BeneditoSierra.rhoC s = ThreeQubitGeometricTangleRefutation.rhoC ψ := by
    ext i j : 1
    simp [BeneditoSierra.rhoC, ThreeQubitGeometricTangleRefutation.rhoC, hρ,
      BeneditoSierra.partialTraceLeft, PartialTraceMutualInformation.partialTraceLeft,
      Matrix.sum_apply, Fin.sum_univ_two] <;> ring
  have hBloch (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
      BeneditoSierra.bloch ρ = ActualPureQubitCostInfimum.bloch ρ := by
    ext i
    fin_cases i <;>
      simp [BeneditoSierra.bloch, ActualPureQubitCostInfimum.bloch] <;> ring
  have hVectors : BeneditoSierra.blochVectors s =
      ThreeQubitGeometricTangleRefutation.blochVectors ψ := by
    simp only [BeneditoSierra.blochVectors, ThreeQubitGeometricTangleRefutation.blochVectors,
      hA, hB, hC, hBloch]
  have hLengths : BeneditoSierra.blochLengths s =
      ThreeQubitGeometricTangleRefutation.blochLengths ψ := by
    simp only [BeneditoSierra.blochLengths,
      ThreeQubitGeometricTangleRefutation.blochLengths, hVectors]
  have hTangle : BeneditoSierra.tangle s = ThreeQubitGeometricTangleRefutation.tangle ψ := rfl
  have heq := hall s hc hg ht
  rw [hLengths, hTangle] at heq
  exact heq
