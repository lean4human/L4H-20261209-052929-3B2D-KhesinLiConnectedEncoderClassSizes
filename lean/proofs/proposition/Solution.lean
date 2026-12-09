-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Quantum.Codes.KhesinLiEquivalenceClasses

open D5.S3.Quantum.Codes.KhesinLiEquivalenceClasses
  (Step RenormStep Normalized NormalizedStep classSize claim result)

private theorem exactStep {k n : ℕ} {G H : SimpleGraph (Fin k ⊕ Fin n)} :
    khesinLiEncoderStep G H ↔ Step G H := by
  constructor
  · intro h
    cases h with
    | complement v => exact Step.complement G v
    | permuteOutputs σ => exact Step.permuteOutputs G σ
    | permuteInputs τ => exact Step.permuteInputs G τ
    | rowOperation i j hij => exact Step.rowOperation G i j hij
    | removeInputEdge i j => exact Step.removeInputEdge G i j
  · intro h
    cases h with
    | complement v => exact khesinLiEncoderStep.complement G v
    | permuteOutputs σ => exact khesinLiEncoderStep.permuteOutputs G σ
    | permuteInputs τ => exact khesinLiEncoderStep.permuteInputs G τ
    | rowOperation i j hij => exact khesinLiEncoderStep.rowOperation G i j hij
    | removeInputEdge i j => exact khesinLiEncoderStep.removeInputEdge G i j

private theorem exactRenormStep {k n : ℕ} {G H : SimpleGraph (Fin k ⊕ Fin n)} :
    khesinLiRenormStep G H ↔ RenormStep G H := by
  constructor
  · intro h
    cases h with
    | permuteOutputs σ => exact RenormStep.permuteOutputs G σ
    | permuteInputs τ => exact RenormStep.permuteInputs G τ
    | rowOperation i j hij => exact RenormStep.rowOperation G i j hij
    | removeInputEdge i j => exact RenormStep.removeInputEdge G i j
  · intro h
    cases h with
    | permuteOutputs σ => exact khesinLiRenormStep.permuteOutputs G σ
    | permuteInputs τ => exact khesinLiRenormStep.permuteInputs G τ
    | rowOperation i j hij => exact khesinLiRenormStep.rowOperation G i j hij
    | removeInputEdge i j => exact khesinLiRenormStep.removeInputEdge G i j

private theorem normalizedStep_eq {k n : ℕ} :
    @khesinLiNormalizedStep k n = @NormalizedStep k n := by
  have step_eq : @khesinLiEncoderStep k n = @Step k n :=
    funext fun _ => funext fun _ => propext exactStep
  have renorm_eq : @khesinLiRenormStep k n = @RenormStep k n :=
    funext fun _ => funext fun _ => propext exactRenormStep
  funext G H
  simp only [khesinLiNormalizedStep, NormalizedStep, step_eq, renorm_eq]
  rfl

private theorem target_iff_claim : wishpool_target_prop ↔ claim := by
  simp only [wishpool_target_prop, claim, khesinLiClassSize, classSize, normalizedStep_eq]
  rfl

theorem wishpool_solution : wishpool_target_prop :=
  target_iff_claim.mpr result
