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
    simp only [BeneditoSierra.rhoA, ThreeQubitGeometricTangleRefutation.rhoA, hρ,
      BeneditoSierra.partialTraceRight, PartialTraceMutualInformation.partialTraceRight]
  have hB : BeneditoSierra.rhoB s = ThreeQubitGeometricTangleRefutation.rhoB ψ := by
    simp only [BeneditoSierra.rhoB, ThreeQubitGeometricTangleRefutation.rhoB, hρ,
      BeneditoSierra.partialTraceRight, PartialTraceMutualInformation.partialTraceRight,
      BeneditoSierra.partialTraceLeft, PartialTraceMutualInformation.partialTraceLeft]
  have hC : BeneditoSierra.rhoC s = ThreeQubitGeometricTangleRefutation.rhoC ψ := by
    simp only [BeneditoSierra.rhoC, ThreeQubitGeometricTangleRefutation.rhoC, hρ,
      BeneditoSierra.partialTraceLeft, PartialTraceMutualInformation.partialTraceLeft]
  have hVectors : BeneditoSierra.blochVectors s =
      ThreeQubitGeometricTangleRefutation.blochVectors ψ := by
    simp [BeneditoSierra.blochVectors, ThreeQubitGeometricTangleRefutation.blochVectors,
      hA, hB, hC, BeneditoSierra.bloch, ActualPureQubitCostInfimum.bloch, neg_mul]
  have hLengths : BeneditoSierra.blochLengths s =
      ThreeQubitGeometricTangleRefutation.blochLengths ψ := by
    simp only [BeneditoSierra.blochLengths,
      ThreeQubitGeometricTangleRefutation.blochLengths, hVectors]
  have hTangle : BeneditoSierra.tangle s = ThreeQubitGeometricTangleRefutation.tangle ψ := rfl
  have heq := hall s hc hg ht
  rw [hLengths, hTangle] at heq
  exact heq
