module

public import PhyslibAlpha.Staging.Geometry.Symplectic.Cotangent.Bundle.Legendre.Basic
public import PhyslibAlpha.Staging.Geometry.Symplectic.Hamiltonian.Manifold
import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import PhyslibAlpha.Staging.Geometry.Manifold.LocalDiffeomorph.Basic
public import Mathlib.Data.Bundle

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

section Hyperregular

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {L : TangentBundle I M → 𝕜}

/-- A Lagrangian `L : TM → 𝕜` is **hyperregular** when it is regular and its Legendre map
`FL : TM → T*M` is a bijection. For a smooth Lagrangian on a boundaryless manifold this says that
`FL` is a diffeomorphism (`TauCeti.isHyperregularLagrangian_iff_exists_diffeomorph`). -/

structure IsHyperregularLagrangian (L : TangentBundle I M → 𝕜) : Prop where
  /-- A hyperregular Lagrangian is regular. -/
  isRegularLagrangian : IsRegularLagrangian L
  /-- The Legendre map of a hyperregular Lagrangian is a bijection. -/
  bijective_legendreMap : Function.Bijective (legendreMap L)

namespace IsHyperregularLagrangian

variable (h : IsHyperregularLagrangian L)

/-- The **Hamiltonian** `H = E_L ∘ FL⁻¹` of a hyperregular Lagrangian `L`: the energy of the
unique tangent vector with the given Legendre transform. -/

def hamiltonian : CotangentBundle I M → 𝕜 :=
  lagrangianEnergy L ∘ (Equiv.ofBijective _ h.bijective_legendreMap).symm

/-- The Hamiltonian of a hyperregular Lagrangian takes the value `E_L(v)` at `FL(v)`. -/

@[simp]

theorem hamiltonian_legendreMap (v : TangentBundle I M) :
    h.hamiltonian (legendreMap L v) = lagrangianEnergy L v := by
  rw [hamiltonian, Function.comp_apply]
  exact congrArg (lagrangianEnergy L)
    ((Equiv.ofBijective _ h.bijective_legendreMap).symm_apply_apply v)

/-- The Hamiltonian of a hyperregular Lagrangian composed with the Legendre map is the energy. -/

theorem hamiltonian_comp_legendreMap : h.hamiltonian ∘ legendreMap L = lagrangianEnergy L :=
  funext h.hamiltonian_legendreMap

/-- **The Hamiltonian is characterized by `H ∘ FL = E_L`**: since the Legendre map of a
hyperregular Lagrangian is onto, this determines `H`. -/

theorem eq_hamiltonian_iff {K : CotangentBundle I M → 𝕜} :
    K = h.hamiltonian ↔ K ∘ legendreMap L = lagrangianEnergy L := by
  refine ⟨fun hK ↦ hK ▸ h.hamiltonian_comp_legendreMap, fun hK ↦ funext fun p ↦ ?_⟩
  obtain ⟨v, rfl⟩ := h.bijective_legendreMap.2 p
  rw [h.hamiltonian_legendreMap, ← hK, Function.comp_apply]

end IsHyperregularLagrangian

end Hyperregular

section Diffeomorph

variable {𝕜 E H : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I.tangent (TangentBundle I M)] {L : TangentBundle I M → 𝕜}

namespace IsHyperregularLagrangian

variable (h : IsHyperregularLagrangian L) (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) ∞ L)

/-- The **Legendre diffeomorphism** `TM ≃ T*M` of a smooth hyperregular Lagrangian on a
boundaryless manifold: its forward map is the Legendre map. -/

def legendreDiffeomorph :
    TangentBundle I M ≃ₘ⟮I.tangent, I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)⟯ CotangentBundle I M :=
  (h.isRegularLagrangian.isLocalDiffeomorph_legendreMap hL).diffeomorphOfBijective
    h.bijective_legendreMap

/-- The Legendre diffeomorphism is the Legendre map. -/

@[simp]

theorem coe_legendreDiffeomorph : ⇑(h.legendreDiffeomorph hL) = legendreMap L :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

/-- The inverse of the Legendre diffeomorphism undoes the Legendre map. -/

@[simp]

theorem legendreDiffeomorph_symm_apply_legendreMap (v : TangentBundle I M) :
    (h.legendreDiffeomorph hL).symm (legendreMap L v) = v := by
  rw [← coe_legendreDiffeomorph h hL, Diffeomorph.symm_apply_apply]

/-- The Hamiltonian of a hyperregular Lagrangian is the energy composed with the inverse of the
Legendre diffeomorphism. -/

theorem hamiltonian_eq_comp_symm :
    h.hamiltonian = lagrangianEnergy L ∘ (h.legendreDiffeomorph hL).symm :=
  (h.eq_hamiltonian_iff.2 (funext fun v ↦ by
    rw [Function.comp_apply, Function.comp_apply, legendreDiffeomorph_symm_apply_legendreMap])).symm

/-- **The Hamiltonian of a smooth hyperregular Lagrangian is smooth.** -/

theorem contMDiff_hamiltonian (hL : ContMDiff I.tangent 𝓘(𝕜, 𝕜) ∞ L) :
    ContMDiff (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) 𝓘(𝕜, 𝕜) ∞ h.hamiltonian := by
  rw [h.hamiltonian_eq_comp_symm hL]
  exact (contMDiff_lagrangianEnergy hL le_rfl).comp (h.legendreDiffeomorph hL).symm.contMDiff

end IsHyperregularLagrangian

end Diffeomorph

section Symplectic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I.tangent (TangentBundle I M)]
  {L : TangentBundle I M → ℝ}

variable [FiniteDimensional ℝ E]

namespace IsHyperregularLagrangian

variable (h : IsHyperregularLagrangian L) (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)

/-- **The Legendre map conjugates the Lagrangian and Hamiltonian flows.** For a smooth
hyperregular Lagrangian `L` on a finite-dimensional boundaryless manifold, a curve `γ` in `TM` is
an integral curve of the Hamiltonian vector field of the energy `E_L` for the Cartan two-form `ω_L`
exactly when `FL ∘ γ` is an integral curve of the Hamiltonian vector field of `H = E_L ∘ FL⁻¹` for
the canonical symplectic form of `T*M`. -/

theorem isMIntegralCurve_legendreMap_comp_iff {γ : ℝ → TangentBundle I M} :
    IsMIntegralCurve (legendreMap L ∘ γ)
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField h.hamiltonian) ↔
      IsMIntegralCurve γ ((cartanTwoForm L hL).hamiltonianVectorField (lagrangianEnergy L)) := by
  have hω := CotangentBundle.isSymplectic_symplecticForm (I := I) (M := M)
  have hωL := h.isRegularLagrangian.isSymplectic_cartanTwoForm hL
  set Φ := h.legendreDiffeomorph hL
  have hΦ : SmoothForm.mpullback Φ Φ.contMDiff (CotangentBundle.symplecticForm I M) =
      cartanTwoForm L hL := by
    simpa only [Φ, coe_legendreDiffeomorph] using mpullback_legendreMap_symplecticForm hL
  constructor
  · intro hγ
    -- Pull back along the inverse Legendre diffeomorphism, which carries `H` to `E_L`.
    have hE : lagrangianEnergy L ∘ Φ.symm = h.hamiltonian :=
      (h.hamiltonian_eq_comp_symm hL).symm
    have := hω.isNondegenerate.isMIntegralCurve_comp_hamiltonianVectorField hωL.isNondegenerate
      Φ.symm.contMDiff (SmoothForm.mpullback_symm_eq_of_mpullback_eq hΦ)
      (fun t ↦ (Φ.symm.isInvertible_mfderiv (by simp)).surjective)
      (fun t ↦ ((contMDiff_lagrangianEnergy (m := ∞) hL le_rfl) _).mdifferentiableAt
        (by simp))
      (hE ▸ hγ)
    have hid : ⇑Φ.symm ∘ (legendreMap L ∘ γ) = γ :=
      funext fun t ↦ h.legendreDiffeomorph_symm_apply_legendreMap hL (γ t)
    rwa [hid] at this
  · intro hγ
    exact hωL.isNondegenerate.isMIntegralCurve_comp_hamiltonianVectorField hω.isNondegenerate
      (contMDiff_legendreMap hL le_rfl) (mpullback_legendreMap_symplecticForm hL)
      (fun t ↦ ((h.isRegularLagrangian.isLocalDiffeomorph_legendreMap hL).isInvertible_mfderiv
        (by simp) _).surjective)
      (fun t ↦ ((h.contMDiff_hamiltonian hL _).mdifferentiableAt (by simp)))
      (h.hamiltonian_comp_legendreMap ▸ hγ)

end IsHyperregularLagrangian

end Symplectic

section Mechanical

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {g : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

end Mechanical

end TauCeti
