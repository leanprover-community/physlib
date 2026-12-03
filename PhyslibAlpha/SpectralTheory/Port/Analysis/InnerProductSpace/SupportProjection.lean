/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.Adjoint
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.Orthogonal
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.CfcPositive
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import PhyslibAlpha.SpectralTheory.Port.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# Support projections and Sakai's spectral resolution

For a bounded self-adjoint operator `a`, Sakai's resolution `e(λ) = s((λ1 - a)⁺)` — the
support projection of the positive part of `λ1 - a` — is increasing, left-continuous in the
strong operator topology and reconstructs `a` as a Riemann–Stieltjes integral
([Sakai, *C⋆-algebras and W⋆-algebras*, 1.11][sakai1971cstar]), with no measure theory.  The
support projection is mathlib's `(LinearMap.ker a)ᗮ.starProjection`.

## Main results

* `ContinuousLinearMap.comp_starProjection_eq_iff`,
  `ContinuousLinearMap.comp_starProjection_ker_orthogonal`
* `ContinuousLinearMap.tendsto_cfc_min_one_mul_apply`: `s(f) = s-lim cfc (min 1 (n ·)) f`
* `ContinuousLinearMap.sakaiResolution`, the sandwich
  `λ (e(μ) - e(λ)) ≤ a (e(μ) - e(λ)) ≤ μ (e(μ) - e(λ))`,
  `ContinuousLinearMap.tendsto_sakaiResolution_apply_nhdsWithin_Iio` (left-continuity) and
  `ContinuousLinearMap.norm_sub_sum_smul_sakaiResolution_le` (reconstruction)

## References

* [S. Sakai, *C⋆-algebras and W⋆-algebras*, 1.10–1.11][sakai1971cstar]

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/SupportProjection.lean`, with the author's permission.
-/

@[expose] public section

namespace ContinuousLinearMap

section General

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

omit [CompleteSpace E] in
/-- Precomposition with the orthogonal projection onto `U` leaves a continuous linear map
unchanged exactly when the map vanishes on `Uᗮ`. -/
theorem comp_starProjection_eq_iff (a : E →L[𝕜] F) (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] :
    a ∘L U.starProjection = a ↔ Uᗮ ≤ LinearMap.ker (a : E →ₗ[𝕜] F) := by
  constructor
  · intro h y hy
    have hp : U.starProjection y = 0 := by
      have : U.orthogonalProjectionOnto y = 0 :=
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hy
      simp [Submodule.starProjection_apply, this]
    have := congrArg (fun T : E →L[𝕜] F => T y) h
    simpa [hp] using this.symm
  · intro h
    ext x
    have hmem : x - U.starProjection x ∈ Uᗮ :=
      Submodule.sub_starProjection_mem_orthogonal x
    have hz : a x - a (U.starProjection x) = 0 := by
      simpa [map_sub] using h hmem
    simpa using (sub_eq_zero.mp hz).symm

/-- Every continuous linear map is unchanged by precomposition with the orthogonal projection
onto the orthogonal complement of its kernel — the *support projection* of the map. -/
theorem comp_starProjection_ker_orthogonal (a : E →L[𝕜] F) :
    a ∘L (LinearMap.ker (a : E →ₗ[𝕜] F))ᗮ.starProjection = a := by
  refine (comp_starProjection_eq_iff a _).mpr ?_
  rw [Submodule.orthogonal_orthogonal_eq_closure]
  have hcl : IsClosed ((LinearMap.ker (a : E →ₗ[𝕜] F) : Submodule 𝕜 E) : Set E) :=
    IsClosed.preimage a.continuous isClosed_singleton
  rw [hcl.submodule_topologicalClosure_eq]

/-- A self-adjoint operator leaving a subspace invariant leaves its orthogonal complement
invariant. -/
theorem _root_.IsSelfAdjoint.mapsTo_orthogonal {b : E →L[𝕜] E} (hb : IsSelfAdjoint b)
    {U : Submodule 𝕜 E} (hU : ∀ x ∈ U, b x ∈ U) : ∀ y ∈ Uᗮ, b y ∈ Uᗮ := by
  intro y hy u hu
  have h1 : inner 𝕜 u (b y) = inner 𝕜 (b u) y := by
    rw [← ContinuousLinearMap.star_inner_right, hb.star_eq]
  rw [h1]
  exact hy (b u) (hU u hu)

omit [CompleteSpace E] in
/-- An operator leaving both a subspace and its orthogonal complement invariant commutes with
the orthogonal projection. -/
theorem _root_.Submodule.starProjection_comm {b : E →L[𝕜] E} {U : Submodule 𝕜 E}
    [U.HasOrthogonalProjection] (hU : ∀ x ∈ U, b x ∈ U) (hU' : ∀ y ∈ Uᗮ, b y ∈ Uᗮ) :
    b ∘L U.starProjection = U.starProjection ∘L b := by
  ext x
  have hmem : U.starProjection x ∈ U := U.starProjection_apply_mem x
  have hmem' : x - U.starProjection x ∈ Uᗮ := U.sub_starProjection_mem_orthogonal x
  simp only [ContinuousLinearMap.comp_apply]
  have hsplit : b x = b (U.starProjection x) + b (x - U.starProjection x) := by
    rw [← map_add]; congr 1; abel
  rw [hsplit, map_add]
  have h1 : U.starProjection (b (U.starProjection x)) = b (U.starProjection x) :=
    Submodule.starProjection_eq_self_iff.mpr (hU _ hmem)
  have h2 : U.starProjection (b (x - U.starProjection x)) = 0 := by
    have hz := hU' _ hmem'
    have h0 : U.orthogonalProjectionOnto (b (x - U.starProjection x)) = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hz
    rw [Submodule.starProjection_apply, h0, Submodule.coe_zero]
  rw [h1, h2, add_zero]

end General

section Sakai

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## The support projection as a strong limit -/

open Filter in
/-- The support projection is the strong limit of `min(1, n f)`: for a nonnegative operator
`f`, `cfc (min 1 (n ·)) f x → P x` where `P` is the projection onto `(ker f)ᗮ`, the closure of the
range of `f`.

On `ker f` every `cfc (min 1 (n ·)) f` vanishes -- it is squeezed between `0` and `n • f`, so its
quadratic form vanishes there and `apply_eq_zero_of_re_inner_eq_zero` applies; no approximation
argument is needed.  On the range, `cfc (min 1 (n ·)) f (f w) - f w = cfc (min 1 (n ·) · - id) f w`
has norm at most `‖w‖ / n` by the isometric calculus and the uniform bound
`‖cfc (min 1 (n ·)) f‖ ≤ 1` carries the convergence to the closure. -/
theorem tendsto_cfc_min_one_mul_apply (f : H →L[ℂ] H) (hf : 0 ≤ f) (x : H) :
    Tendsto (fun n : ℕ => cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f x) atTop
      (nhds ((LinearMap.ker (f : H →ₗ[ℂ] H))ᗮ.starProjection x)) := by
  have hsa : IsSelfAdjoint f := .of_nonneg hf
  have hspec : ∀ s ∈ _root_.spectrum ℝ f, 0 ≤ s := fun s hs => spectrum_nonneg_of_nonneg hf hs
  -- (A) `cfc (h n) f` kills `ker f`
  have hA : ∀ (n : ℕ), ∀ y ∈ LinearMap.ker (f : H →ₗ[ℂ] H),
      cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f y = 0 := by
    intro n y hy
    have hy0 : f y = 0 := hy
    have h0 : (0 : H →L[ℂ] H) ≤ cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f :=
      cfc_nonneg fun s hs => le_min zero_le_one (mul_nonneg n.cast_nonneg (hspec s hs))
    have hle : cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f ≤ (n : ℝ) • f := by
      rw [← cfc_const_mul_id (n : ℝ) f]
      exact cfc_mono fun s _ => min_le_right _ _
    refine apply_eq_zero_of_re_inner_eq_zero h0 y
      (le_antisymm ?_ (re_inner_nonneg_of_nonneg h0 y))
    have := re_inner_nonneg_of_nonneg (sub_nonneg.mpr hle) y
    rw [_root_.sub_apply, _root_.smul_apply, hy0, smul_zero, zero_sub, inner_neg_right,
      map_neg] at this
    linarith
  -- (B) on `(ker f)ᗮ = closure (range f)`, `cfc (h n) f y → y`
  have hB : ∀ y ∈ (LinearMap.ker (f : H →ₗ[ℂ] H))ᗮ,
      Tendsto (fun n : ℕ => cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f y) atTop (nhds y) := by
    intro y hy
    rw [orthogonal_ker, hsa.adjoint_eq] at hy
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hy' : y ∈ closure (f.range : Set H) := by
      rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hy
    obtain ⟨z, hz, hzy⟩ := Metric.mem_closure_iff.mp hy' (ε / 3) (by positivity)
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hz
    obtain ⟨N, hN⟩ := exists_nat_gt (3 * ‖w‖ / ε)
    refine ⟨N + 1, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt hn
    have hnN : (N : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hn
    have hnorm1 : ‖cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f‖ ≤ 1 :=
      norm_cfc_le zero_le_one fun s hs => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [le_min zero_le_one (mul_nonneg n.cast_nonneg (hspec s hs))],
          min_le_left _ _⟩
    have hcomp : cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f (f w) - f w
        = cfc (fun s : ℝ => min 1 ((n : ℝ) * s) * s - s) f w := by
      rw [cfc_sub (fun s : ℝ => min 1 ((n : ℝ) * s) * s) (fun s : ℝ => s) f,
        cfc_mul (fun s : ℝ => min 1 ((n : ℝ) * s)) (fun s : ℝ => s) f, cfc_id' ℝ f,
        _root_.sub_apply, mul_apply_eq_comp]
    have hnorm2 : ‖cfc (fun s : ℝ => min 1 ((n : ℝ) * s) * s - s) f‖ ≤ 1 / n :=
      norm_cfc_le (by positivity) fun s hs => by
        rw [Real.norm_eq_abs]
        -- `|min 1 (n s) * s - s| ≤ 1 / n` for `0 ≤ s`, `1 ≤ n`
        have hs := hspec s hs
        have hn0 : (0 : ℝ) < n := by linarith
        rcases le_or_gt 1 ((n : ℝ) * s) with h | h
        · rw [min_eq_left h, one_mul, sub_self, abs_zero]; positivity
        · rw [min_eq_right h.le]
          have hs' : s < 1 / n := by rw [lt_div_iff₀ hn0]; linarith
          have h1 : 0 ≤ (n : ℝ) * s * s := by positivity
          rw [abs_le]
          exact ⟨by linarith, by nlinarith⟩
    have hterm2 : ‖cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f (f w) - f w‖ < ε / 3 := by
      rw [hcomp]
      calc ‖cfc (fun s : ℝ => min 1 ((n : ℝ) * s) * s - s) f w‖
          ≤ ‖cfc (fun s : ℝ => min 1 ((n : ℝ) * s) * s - s) f‖ * ‖w‖ := le_opNorm _ _
        _ ≤ (1 / n) * ‖w‖ := mul_le_mul_of_nonneg_right hnorm2 (norm_nonneg _)
        _ < ε / 3 := by
            rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by linarith)]
            rw [div_lt_iff₀ hε] at hN
            nlinarith [norm_nonneg w]
    rw [dist_eq_norm] at hzy ⊢
    change ‖y - f w‖ < ε / 3 at hzy
    calc ‖cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f y - y‖
        = ‖cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f (y - f w)
            + (cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f (f w) - f w) + (f w - y)‖ := by
          congr 1; rw [map_sub]; abel
      _ ≤ ‖cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f (y - f w)‖
            + ‖cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f (f w) - f w‖ + ‖f w - y‖ :=
          norm_add₃_le
      _ ≤ 1 * ‖y - f w‖ + ‖cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f (f w) - f w‖
            + ‖f w - y‖ := by
          gcongr
          exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg _))
      _ < ε := by
          rw [norm_sub_rev (f w) y, one_mul]
          linarith
  -- (C) combine along `x = P x + (x - P x)`
  have hPx : (LinearMap.ker (f : H →ₗ[ℂ] H))ᗮ.starProjection x
      ∈ (LinearMap.ker (f : H →ₗ[ℂ] H))ᗮ := Submodule.starProjection_apply_mem _ x
  have hrest : x - (LinearMap.ker (f : H →ₗ[ℂ] H))ᗮ.starProjection x
      ∈ LinearMap.ker (f : H →ₗ[ℂ] H) := by
    have := Submodule.sub_starProjection_mem_orthogonal
      (K := (LinearMap.ker (f : H →ₗ[ℂ] H))ᗮ) x
    rwa [f.isClosed_ker.orthogonal_orthogonal] at this
  have heq : (fun n : ℕ => cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f x)
      = fun n : ℕ => cfc (fun s : ℝ => min 1 ((n : ℝ) * s)) f
          ((LinearMap.ker (f : H →ₗ[ℂ] H))ᗮ.starProjection x) := by
    funext n
    conv_lhs => rw [← add_sub_cancel ((LinearMap.ker (f : H →ₗ[ℂ] H))ᗮ.starProjection x) x]
    rw [map_add, hA n _ hrest, add_zero]
  rw [heq]
  exact hB _ hPx

/-! ## Sakai's resolution -/

/-- Sakai's spectral resolution `e(λ) = s((λ1 - a)⁺)` of an operator
(*C⋆-Algebras and W⋆-Algebras*, §1.11): the orthogonal projection onto the orthogonal complement
of the kernel of the positive part of `λ1 - a`.

That this family is increasing, left-continuous and reconstructs a self-adjoint `a` is
Sakai 1.11.3; those are the statements this definition exists to support. -/
noncomputable def sakaiResolution (a : H →L[ℂ] H) (l : ℝ) : H →L[ℂ] H :=
  (LinearMap.ker (((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ.starProjection

/-- Each `e(λ)` is a star projection. -/
theorem isStarProjection_sakaiResolution (a : H →L[ℂ] H) (l : ℝ) :
    IsStarProjection (sakaiResolution a l) :=
  isStarProjection_starProjection

/-- The defining property of `e(λ)`: the positive part of `λ1 - a` is unchanged by it,
`(λ1 - a)⁺ ∘ e(λ) = (λ1 - a)⁺`. -/
theorem posPart_comp_sakaiResolution (a : H →L[ℂ] H) (l : ℝ) :
    ((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) ∘L sakaiResolution a l
      = (l • (1 : H →L[ℂ] H) - a)⁺ :=
  comp_starProjection_ker_orthogonal _

/-- If `b * c = 0` and `c` is self-adjoint, then `b` vanishes on the support of `c`: composing
with the projection onto `(ker c)ᗮ` gives `0`.  The support of a self-adjoint `c` is the closure
of its range (`ContinuousLinearMap.orthogonal_ker`), on which `b` vanishes by `b * c = 0` and
continuity. -/
theorem comp_starProjection_ker_orthogonal_eq_zero {b c : H →L[ℂ] H} (hc : IsSelfAdjoint c)
    (h : b * c = 0) :
    b ∘L (LinearMap.ker (c : H →ₗ[ℂ] H))ᗮ.starProjection = 0 := by
  have hrange : (LinearMap.ker (c : H →ₗ[ℂ] H))ᗮ ≤ LinearMap.ker (b : H →ₗ[ℂ] H) := by
    have h1 := c.orthogonal_ker
    rw [hc.adjoint_eq] at h1
    rw [h1]
    apply Submodule.topologicalClosure_minimal
    · rintro _ ⟨y, rfl⟩
      have := congrArg (fun T : H →L[ℂ] H => T y) h
      simpa using this
    · exact IsClosed.preimage b.continuous isClosed_singleton
  ext x
  have hx : (LinearMap.ker (c : H →ₗ[ℂ] H))ᗮ.starProjection x
      ∈ (LinearMap.ker (c : H →ₗ[ℂ] H))ᗮ :=
    Submodule.starProjection_apply_mem _ x
  simpa using hrange hx

/-- Sakai's identity (*C⋆-Algebras and W⋆-Algebras*, proof of 1.11.2): for self-adjoint `b`,
composing `b` itself with the support projection of `b⁺` recovers the positive part,
`b ∘ s(b⁺) = b⁺`.

`b = b⁺ - b⁻` with `b⁻ b⁺ = 0`, so `b⁻` vanishes on the support of `b⁺` and only `b⁺` survives.
Applied to `b = λ1 - a` this is `(λ1 - a) e(λ) = (λ1 - a)⁺`, from which the sandwich inequality
1.11.2 -- and through it monotonicity and the reconstruction integral -- follows. -/
theorem comp_starProjection_ker_orthogonal_posPart {b : H →L[ℂ] H} (hb : IsSelfAdjoint b) :
    b ∘L (LinearMap.ker ((b⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ.starProjection = b⁺ := by
  have hplus : IsSelfAdjoint (b⁺ : H →L[ℂ] H) :=
    (CFC.posPart_nonneg b).isSelfAdjoint
  have h1 : (b⁺ : H →L[ℂ] H) ∘L _ = (b⁺ : H →L[ℂ] H) :=
    comp_starProjection_ker_orthogonal (b⁺ : H →L[ℂ] H)
  have h2 : (b⁻ : H →L[ℂ] H)
      ∘L (LinearMap.ker ((b⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ.starProjection = 0 :=
    comp_starProjection_ker_orthogonal_eq_zero hplus (CFC.negPart_mul_posPart b)
  calc b ∘L _ = ((b⁺ : H →L[ℂ] H) - b⁻) ∘L _ := by rw [CFC.posPart_sub_negPart b hb]
    _ = b⁺ := by rw [sub_comp, h1, h2, sub_zero]

/-- Sakai's identity for the resolution: `(λ1 - a) ∘ e(λ) = (λ1 - a)⁺`. -/
theorem smul_one_sub_comp_sakaiResolution {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) (l : ℝ) :
    (l • (1 : H →L[ℂ] H) - a) ∘L sakaiResolution a l = (l • (1 : H →L[ℂ] H) - a)⁺ :=
  comp_starProjection_ker_orthogonal_posPart
    (((IsSelfAdjoint.all l).smul (.one _)).sub ha)


/-! ## Monotonicity -/

/-- The positive part of `λ1 - a` is the continuous functional calculus of `t ↦ (λ - t)⁺`. -/
theorem posPart_smul_one_sub_eq_cfc (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) (l : ℝ) :
    ((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) = cfc (fun t : ℝ => (l - t)⁺) a := by
  have h1 : cfc (fun t : ℝ => l - t) a = l • (1 : H →L[ℂ] H) - a := by
    rw [show (fun t : ℝ => l - t) = (fun t : ℝ => (fun _ => l) t - (fun s : ℝ => s) t) from rfl,
      cfc_sub (fun _ : ℝ => l) (fun s : ℝ => s) a, cfc_const l a, cfc_id' ℝ a,
      Algebra.algebraMap_eq_smul_one]
  rw [← h1, CFC.posPart_def, cfcₙ_eq_cfc, ← cfc_comp' (·⁺) (fun t : ℝ => l - t) a]

/-- The negative part of `λ1 - a` is the continuous functional calculus of `t ↦ (λ - t)⁻`. -/
theorem negPart_smul_one_sub_eq_cfc (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) (l : ℝ) :
    ((l • (1 : H →L[ℂ] H) - a)⁻ : H →L[ℂ] H) = cfc (fun t : ℝ => (l - t)⁻) a := by
  have h1 : cfc (fun t : ℝ => l - t) a = l • (1 : H →L[ℂ] H) - a := by
    rw [show (fun t : ℝ => l - t) = (fun t : ℝ => (fun _ => l) t - (fun s : ℝ => s) t) from rfl,
      cfc_sub (fun _ : ℝ => l) (fun s : ℝ => s) a, cfc_const l a, cfc_id' ℝ a,
      Algebra.algebraMap_eq_smul_one]
  rw [← h1, CFC.negPart_def, cfcₙ_eq_cfc, ← cfc_comp' (·⁻) (fun t : ℝ => l - t) a]

/-- As `λ` grows, the positive parts `(λ1 - a)⁺` grow (`cfc_mono` on `t ↦ (λ - t)⁺`), so their
kernels shrink: a vector killed by `(μ1 - a)⁺` is killed by `(λ1 - a)⁺` for `λ ≤ μ`.  This
inclusion carries both the monotonicity of Sakai's resolution and the composition rules. -/
theorem ker_posPart_smul_one_sub_antitone (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) {l m : ℝ}
    (h : l ≤ m) :
    LinearMap.ker (((m • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H)
      ≤ LinearMap.ker (((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
  intro x hx
  have hxm : ((m • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) x = 0 := hx
  have hle : ((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) ≤ (m • (1 : H →L[ℂ] H) - a)⁺ := by
    rw [posPart_smul_one_sub_eq_cfc a ha l, posPart_smul_one_sub_eq_cfc a ha m]
    exact cfc_mono (fun t _ => posPart_mono (by linarith : l - t ≤ m - t))
  have h0l : (0 : H →L[ℂ] H) ≤ (l • (1 : H →L[ℂ] H) - a)⁺ := CFC.posPart_nonneg _
  have hre : RCLike.re (inner ℂ x (((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) x)) = 0 := by
    have hub := re_inner_nonneg_of_nonneg (sub_nonneg.mpr hle) x
    have hlb := re_inner_nonneg_of_nonneg h0l x
    have hxm0 : RCLike.re (inner ℂ x (((m • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) x)) = 0 := by
      rw [hxm]; simp
    simp only [_root_.sub_apply, inner_sub_right, map_sub] at hub
    linarith
  exact apply_eq_zero_of_re_inner_eq_zero h0l x hre

/-- Sakai's resolution is increasing (*C⋆-Algebras and W⋆-Algebras*, 1.11.3 (1)):
`λ ≤ μ` implies `e(λ) ≤ e(μ)` in the operator order. -/
theorem sakaiResolution_mono (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) {l m : ℝ} (h : l ≤ m) :
    sakaiResolution a l ≤ sakaiResolution a m :=
  Submodule.starProjection_le_starProjection_iff.mpr
    (Submodule.orthogonal_le (ker_posPart_smul_one_sub_antitone a ha h))

/-- `e(λ) e(μ) = e(λ)` for `λ ≤ μ`: the ranges are nested and composing orthogonal
projections onto nested subspaces gives the smaller one. -/
theorem sakaiResolution_mul_of_le (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) {l m : ℝ}
    (h : l ≤ m) :
    sakaiResolution a l * sakaiResolution a m = sakaiResolution a l := by
  rw [mul_def]
  exact Submodule.starProjection_comp_starProjection_of_le
    (Submodule.orthogonal_le (ker_posPart_smul_one_sub_antitone a ha h))

/-- `e(μ) e(λ) = e(λ)` for `λ ≤ μ`; the star of `sakaiResolution_mul_of_le`. -/
theorem mul_sakaiResolution_of_le (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) {l m : ℝ}
    (h : l ≤ m) :
    sakaiResolution a m * sakaiResolution a l = sakaiResolution a l :=
  calc sakaiResolution a m * sakaiResolution a l
      = star (sakaiResolution a l * sakaiResolution a m) := by
        rw [star_mul, (isStarProjection_sakaiResolution a l).isSelfAdjoint.star_eq,
          (isStarProjection_sakaiResolution a m).isSelfAdjoint.star_eq]
    _ = star (sakaiResolution a l) := by rw [sakaiResolution_mul_of_le a ha h]
    _ = sakaiResolution a l := (isStarProjection_sakaiResolution a l).isSelfAdjoint.star_eq

/-! ## Spectral support -/

/-- Below `-‖a‖` the resolution vanishes (Sakai 1.11.3 (3), lower half): `(λ1 - a)⁺` is the
calculus of a function vanishing on the spectrum, hence `0` and the projection onto the
orthogonal complement of `ker 0 = ⊤` is `0`. -/
theorem sakaiResolution_eq_zero [Nontrivial H] (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) {l : ℝ}
    (hl : l < -‖a‖) : sakaiResolution a l = 0 := by
  have hpos : ((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) = 0 := by
    rw [posPart_smul_one_sub_eq_cfc a ha l]
    have heq : (_root_.spectrum ℝ a).EqOn (fun t : ℝ => (l - t)⁺) 0 := by
      intro t ht
      have hb := abs_le.mp (by simpa using spectrum.norm_le_norm_of_mem ht)
      have : l - t ≤ 0 := by linarith [hb.1]
      simpa [Pi.zero_apply] using posPart_eq_zero.mpr this
    rw [cfc_congr heq, cfc_zero]
  have hker : (LinearMap.ker (((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ = ⊥ := by
    rw [hpos]
    simp [Submodule.top_orthogonal_eq_bot]
  exact (Submodule.starProjection_inj.mpr hker).trans Submodule.starProjection_bot

/-- Above `‖a‖` the resolution is the identity (Sakai 1.11.3 (3), upper half): `(λ - ·)⁺` is
strictly positive on the spectrum, so `(λ1 - a)⁺` is invertible with trivial kernel and the
projection onto `⊥ᗮ = ⊤` is `1`. -/
theorem sakaiResolution_eq_one [Nontrivial H] (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) {l : ℝ}
    (hl : ‖a‖ < l) : sakaiResolution a l = 1 := by
  have hne : ∀ t ∈ _root_.spectrum ℝ a, (fun t : ℝ => (l - t)⁺) t ≠ 0 := by
    intro t ht
    have hb := abs_le.mp (by simpa using spectrum.norm_le_norm_of_mem ht)
    have hlt : 0 < l - t := by linarith [hb.2]
    simpa [posPart_eq_zero] using not_le.mpr hlt
  have hunit : IsUnit (((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H)) := by
    rw [posPart_smul_one_sub_eq_cfc a ha l]
    exact (isUnit_cfc_iff _ a).mpr hne
  have hker : (LinearMap.ker (((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ = ⊤ := by
    obtain ⟨u, hu⟩ := hunit
    have hinj : Function.Injective (((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H)) := by
      intro x y hxy
      have h1 := congrArg (fun z => (↑u⁻¹ : H →L[ℂ] H) z) hxy
      rw [← hu] at h1
      have h2 : ((↑u⁻¹ * ↑u : H →L[ℂ] H)) x = ((↑u⁻¹ * ↑u : H →L[ℂ] H)) y := by
        rw [mul_apply_eq_comp, mul_apply_eq_comp]; exact h1
      rw [Units.inv_mul] at h2
      simpa using h2
    have : LinearMap.ker (((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H) = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    rw [this, Submodule.bot_orthogonal_eq_top]
  exact (Submodule.starProjection_inj.mpr hker).trans Submodule.starProjection_top'


/-! ## Commutation -/

/-- A self-adjoint operator commuting with `c` commutes with the support projection of `c`. -/
theorem commute_starProjection_ker_orthogonal {b c : H →L[ℂ] H} (hb : IsSelfAdjoint b)
    (hbc : Commute b c) :
    Commute b ((LinearMap.ker (c : H →ₗ[ℂ] H))ᗮ.starProjection) := by
  have hker : ∀ x ∈ LinearMap.ker (c : H →ₗ[ℂ] H), b x ∈ LinearMap.ker (c : H →ₗ[ℂ] H) := by
    intro x hx
    have hx0 : c x = 0 := hx
    change c (b x) = 0
    calc c (b x) = (c * b) x := rfl
      _ = (b * c) x := by rw [← hbc.eq]
      _ = b (c x) := rfl
      _ = 0 := by rw [hx0, map_zero]
  have horth := hb.mapsTo_orthogonal hker
  have hbidual : (LinearMap.ker (c : H →ₗ[ℂ] H))ᗮᗮ = LinearMap.ker (c : H →ₗ[ℂ] H) :=
    c.isClosed_ker.orthogonal_orthogonal
  have horth2 : ∀ y ∈ (LinearMap.ker (c : H →ₗ[ℂ] H))ᗮᗮ,
      b y ∈ (LinearMap.ker (c : H →ₗ[ℂ] H))ᗮᗮ := by
    rw [hbidual]; exact hker
  have h := Submodule.starProjection_comm horth horth2
  change b * _ = _ * b
  ext x
  have := congrFun (congrArg (⇑) h) x
  simpa [mul_apply_eq_comp] using this


/-- `a` commutes with each `e(λ)`. -/
theorem commute_sakaiResolution (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) (l : ℝ) :
    Commute a (sakaiResolution a l) := by
  have hc : Commute a ((l • (1 : H →L[ℂ] H) - a)⁺) := by
    rw [posPart_smul_one_sub_eq_cfc a ha l]
    exact ((Commute.refl a).cfc_real _).symm
  exact commute_starProjection_ker_orthogonal ha hc


/-! ## The sandwich -/

/-- The lower half of Sakai's sandwich (*C⋆-Algebras and W⋆-Algebras*, proof of 1.11.1):
for `λ ≤ μ`, `λ (e(μ) - e(λ)) ≤ a (e(μ) - e(λ))`.

The difference is `(λ1 - a)⁻ e(μ)`, a product of commuting nonnegative operators:
`(λ1 - a) e(μ) = (λ1 - a)⁺ - (λ1 - a)⁻ e(μ)` since `(λ1 - a)⁺ e(μ) = (λ1 - a)⁺`, while
`(λ1 - a) e(λ) = (λ1 - a)⁺` is the defining identity. -/
theorem smul_sub_le_mul_sub_sakaiResolution (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) {l m : ℝ}
    (h : l ≤ m) :
    l • (sakaiResolution a m - sakaiResolution a l)
      ≤ a * (sakaiResolution a m - sakaiResolution a l) := by
  rw [← sub_nonneg]
  have h2 : (l • (1 : H →L[ℂ] H) - a) * sakaiResolution a l
      = (l • (1 : H →L[ℂ] H) - a)⁺ := by
    rw [mul_def]; exact smul_one_sub_comp_sakaiResolution ha l
  have h4 : ((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) * sakaiResolution a m
      = (l • (1 : H →L[ℂ] H) - a)⁺ := by
    calc ((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) * sakaiResolution a m
        = ((l • (1 : H →L[ℂ] H) - a) * sakaiResolution a l) * sakaiResolution a m := by rw [h2]
      _ = (l • (1 : H →L[ℂ] H) - a) * (sakaiResolution a l * sakaiResolution a m) :=
          mul_assoc ..
      _ = (l • (1 : H →L[ℂ] H) - a) * sakaiResolution a l := by
          rw [sakaiResolution_mul_of_le a ha h]
      _ = _ := h2
  have h5 : (l • (1 : H →L[ℂ] H) - a) * sakaiResolution a m
      = ((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H)
        - ((l • (1 : H →L[ℂ] H) - a)⁻ : H →L[ℂ] H) * sakaiResolution a m := by
    conv_lhs => rw [← CFC.posPart_sub_negPart (l • (1 : H →L[ℂ] H) - a)
      (((IsSelfAdjoint.all l).smul (.one _)).sub ha)]
    rw [sub_mul, h4]
  have key : a * (sakaiResolution a m - sakaiResolution a l)
      - l • (sakaiResolution a m - sakaiResolution a l)
      = ((l • (1 : H →L[ℂ] H) - a)⁻ : H →L[ℂ] H) * sakaiResolution a m := by
    calc a * (sakaiResolution a m - sakaiResolution a l)
        - l • (sakaiResolution a m - sakaiResolution a l)
        = -((l • (1 : H →L[ℂ] H) - a) * (sakaiResolution a m - sakaiResolution a l)) := by
          rw [sub_mul, smul_mul_assoc, one_mul, neg_sub]
      _ = -((l • (1 : H →L[ℂ] H) - a) * sakaiResolution a m
          - (l • (1 : H →L[ℂ] H) - a) * sakaiResolution a l) := by rw [mul_sub]
      _ = ((l • (1 : H →L[ℂ] H) - a)⁻ : H →L[ℂ] H) * sakaiResolution a m := by
          rw [h5, h2]; abel
  rw [key]
  have hc : Commute (((l • (1 : H →L[ℂ] H) - a)⁻ : H →L[ℂ] H)) (sakaiResolution a m) := by
    rw [negPart_smul_one_sub_eq_cfc a ha l]
    exact (commute_sakaiResolution a ha m).cfc_real _
  exact hc.mul_nonneg (CFC.negPart_nonneg _) (isStarProjection_sakaiResolution a m).nonneg

/-- The upper half of Sakai's sandwich (*C⋆-Algebras and W⋆-Algebras*, proof of 1.11.1):
for `λ ≤ μ`, `a (e(μ) - e(λ)) ≤ μ (e(μ) - e(λ))`.

The difference is `(μ1 - a)⁺ (1 - e(λ))`, a product of commuting nonnegative operators:
`(μ1 - a) e(μ) = (μ1 - a)⁺` is the defining identity and
`(μ1 - a) e(λ) = (μ1 - a) e(μ) e(λ) = (μ1 - a)⁺ e(λ)`. -/
theorem mul_sub_le_smul_sub_sakaiResolution (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) {l m : ℝ}
    (h : l ≤ m) :
    a * (sakaiResolution a m - sakaiResolution a l)
      ≤ m • (sakaiResolution a m - sakaiResolution a l) := by
  rw [← sub_nonneg]
  have h2 : (m • (1 : H →L[ℂ] H) - a) * sakaiResolution a m
      = (m • (1 : H →L[ℂ] H) - a)⁺ := by
    rw [mul_def]; exact smul_one_sub_comp_sakaiResolution ha m
  have h3 : (m • (1 : H →L[ℂ] H) - a) * sakaiResolution a l
      = ((m • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) * sakaiResolution a l := by
    calc (m • (1 : H →L[ℂ] H) - a) * sakaiResolution a l
        = (m • (1 : H →L[ℂ] H) - a) * (sakaiResolution a m * sakaiResolution a l) := by
          rw [mul_sakaiResolution_of_le a ha h]
      _ = ((m • (1 : H →L[ℂ] H) - a) * sakaiResolution a m) * sakaiResolution a l :=
          (mul_assoc _ _ _).symm
      _ = _ := by rw [h2]
  have key : m • (sakaiResolution a m - sakaiResolution a l)
      - a * (sakaiResolution a m - sakaiResolution a l)
      = ((m • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) * (1 - sakaiResolution a l) := by
    calc m • (sakaiResolution a m - sakaiResolution a l)
        - a * (sakaiResolution a m - sakaiResolution a l)
        = (m • (1 : H →L[ℂ] H) - a) * (sakaiResolution a m - sakaiResolution a l) := by
          rw [sub_mul, smul_mul_assoc, one_mul]
      _ = (m • (1 : H →L[ℂ] H) - a) * sakaiResolution a m
          - (m • (1 : H →L[ℂ] H) - a) * sakaiResolution a l := mul_sub ..
      _ = ((m • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) * (1 - sakaiResolution a l) := by
          rw [h2, h3, mul_sub, mul_one]
  rw [key]
  have hc : Commute (((m • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H)) (1 - sakaiResolution a l) := by
    have hcp : Commute (((m • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H)) (sakaiResolution a l) := by
      rw [posPart_smul_one_sub_eq_cfc a ha m]
      exact (commute_sakaiResolution a ha l).cfc_real _
    exact (Commute.one_right _).sub_right hcp
  exact hc.mul_nonneg (CFC.posPart_nonneg _)
    (isStarProjection_sakaiResolution a l).one_sub_nonneg


/-! ## Reconstruction -/

/-- The bounded self-adjoint spectral theorem, Riemann--Stieltjes form (*C⋆-Algebras and
W⋆-Algebras*, 1.11.1): every tagged partition `l 0 < -‖a‖`, `‖a‖ < l n` with mesh at most `δ`
and tags `ξ k ∈ [l k, l (k+1)]` reconstructs `a` from its resolution to within `δ`:

  `‖a - ∑ ξ_k (e(l_{k+1}) - e(l_k))‖ ≤ δ`.

The differences `e(l_{k+1}) - e(l_k)` are nonnegative (monotonicity) and telescope to
`e(l n) - e(l 0) = 1 - 0 = 1` (spectral support), so `a - ∑ ξ_k Δe_k = ∑ (a Δe_k - ξ_k Δe_k)`
and the sandwich bounds each summand between `(l k - ξ k) • Δe_k` and `(l (k+1) - ξ k) • Δe_k`.
Summing gives `-δ • 1 ≤ a - ∑ ξ_k Δe_k ≤ δ • 1` and the two-sided norm-order bridge
`IsSelfAdjoint.mem_Icc_algebraMap_iff_norm_le` converts the order bound into the norm bound.

Letting the mesh shrink, `a` is the norm limit of its spectral Riemann--Stieltjes sums; every
statement of the bounded spectral theorem (multiplication form, PVM form, functional calculus)
is a repackaging of this approximation. -/
theorem norm_sub_sum_smul_sakaiResolution_le [Nontrivial H] (a : H →L[ℂ] H)
    (ha : IsSelfAdjoint a) {n : ℕ} {l ξ : ℕ → ℝ} {δ : ℝ}
    (hmono : ∀ k < n, l k ≤ l (k + 1))
    (h0 : l 0 < -‖a‖) (hn : ‖a‖ < l n)
    (hξ : ∀ k < n, ξ k ∈ Set.Icc (l k) (l (k + 1)))
    (hmesh : ∀ k < n, l (k + 1) - l k ≤ δ) :
    ‖a - ∑ k ∈ Finset.range n,
        ξ k • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k))‖ ≤ δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exfalso; linarith [norm_nonneg a]
  have hd0 : ∀ k, k < n →
      (0 : H →L[ℂ] H) ≤ sakaiResolution a (l (k + 1)) - sakaiResolution a (l k) :=
    fun k hk => sub_nonneg.mpr (sakaiResolution_mono a ha (hmono k hk))
  have htel : ∑ k ∈ Finset.range n,
      (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k)) = 1 := by
    rw [Finset.sum_range_sub (fun k => sakaiResolution a (l k)) n,
      sakaiResolution_eq_one a ha hn, sakaiResolution_eq_zero a ha h0, sub_zero]
  have hsplit : a - ∑ k ∈ Finset.range n,
        ξ k • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k))
      = ∑ k ∈ Finset.range n,
        (a * (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k))
          - ξ k • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k))) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htel, mul_one]
  have hupper : a - ∑ k ∈ Finset.range n,
        ξ k • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k))
      ≤ δ • (1 : H →L[ℂ] H) := by
    rw [hsplit, ← htel, Finset.smul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    have h1 := mul_sub_le_smul_sub_sakaiResolution a ha (hmono k hk)
    calc a * (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k))
          - ξ k • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k))
        ≤ l (k + 1) • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k))
          - ξ k • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k)) :=
          sub_le_sub_right h1 _
      _ = (l (k + 1) - ξ k) • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k)) :=
          (sub_smul _ _ _).symm
      _ ≤ δ • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k)) := by
          rw [← sub_nonneg, ← sub_smul]
          have := (hξ k hk).1
          have := hmesh k hk
          exact smul_nonneg (by linarith) (hd0 k hk)
  have hlower : (-δ) • (1 : H →L[ℂ] H)
      ≤ a - ∑ k ∈ Finset.range n,
        ξ k • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k)) := by
    rw [hsplit, ← htel, Finset.smul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    have h1 := smul_sub_le_mul_sub_sakaiResolution a ha (hmono k hk)
    calc (-δ) • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k))
        ≤ (l k - ξ k) • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k)) := by
          rw [← sub_nonneg, ← sub_smul]
          have := (hξ k hk).2
          have := hmesh k hk
          exact smul_nonneg (by linarith) (hd0 k hk)
      _ = l k • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k))
          - ξ k • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k)) :=
          sub_smul _ _ _
      _ ≤ a * (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k))
          - ξ k • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k)) :=
          sub_le_sub_right h1 _
  have hsa : IsSelfAdjoint (a - ∑ k ∈ Finset.range n,
      ξ k • (sakaiResolution a (l (k + 1)) - sakaiResolution a (l k))) := by
    refine ha.sub ?_
    rw [IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact ((IsSelfAdjoint.all (ξ k)).smul
      ((isStarProjection_sakaiResolution a _).isSelfAdjoint.sub
        (isStarProjection_sakaiResolution a _).isSelfAdjoint)).star_eq
  refine hsa.mem_Icc_algebraMap_iff_norm_le.mp ⟨?_, ?_⟩
  · rw [map_neg, Algebra.algebraMap_eq_smul_one, ← neg_smul]
    exact hlower
  · rw [Algebra.algebraMap_eq_smul_one]
    exact hupper


/-! ## Left-continuity -/

open scoped Topology

/-- Sakai's uniform estimate (proof of 1.11.1): the positive parts are Lipschitz in the
spectral parameter, `‖(λ1-a)⁺ - (μ1-a)⁺‖ ≤ λ - μ` for `μ ≤ λ`.  The pointwise inequality
`(λ-t)⁺ - (μ-t)⁺ ∈ [0, λ-μ]` transfers through the calculus and the norm bound follows from
`CStarAlgebra.norm_le_iff_le_algebraMap` since the difference is nonnegative. -/
theorem norm_posPart_smul_one_sub_sub_le (a : H →L[ℂ] H) (ha : IsSelfAdjoint a) {m l : ℝ}
    (h : m ≤ l) :
    ‖((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) - ((m • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H)‖
      ≤ l - m := by
  have h0 : (0 : H →L[ℂ] H)
      ≤ ((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) - (m • (1 : H →L[ℂ] H) - a)⁺ := by
    rw [sub_nonneg, posPart_smul_one_sub_eq_cfc a ha l, posPart_smul_one_sub_eq_cfc a ha m]
    exact cfc_mono (fun t _ => posPart_mono (by linarith : m - t ≤ l - t))
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (by linarith : (0:ℝ) ≤ l - m) h0,
    posPart_smul_one_sub_eq_cfc a ha l, posPart_smul_one_sub_eq_cfc a ha m,
    ← cfc_sub (fun t : ℝ => (l - t)⁺) (fun t : ℝ => (m - t)⁺) a]
  rw [cfc_le_algebraMap_iff _ _ _]
  intro t ht
  rcases le_or_gt (l - t) 0 with hlt | hlt
  · have h1 : (l - t)⁺ = 0 := posPart_eq_zero.mpr hlt
    have h2 : 0 ≤ (m - t)⁺ := posPart_nonneg _
    linarith
  · have h1 : (l - t)⁺ = l - t := posPart_eq_self.mpr hlt.le
    have h2 : m - t ≤ (m - t)⁺ := le_posPart _
    linarith

/-- The ranges below `λ` fill up the range at `λ`: the closure of the union of the ranges
of `e(μ)`, `μ < λ`, is the range of `e(λ)`.  The forward inclusion is monotonicity; conversely
a vector orthogonal to every range below lies in every `ker (μ1-a)⁺` and the Lipschitz
estimate `norm_posPart_smul_one_sub_sub_le` forces it into `ker (λ1-a)⁺` as `μ ↑ λ`. -/
theorem topologicalClosure_iSup_Iio_ker_orthogonal (a : H →L[ℂ] H) (ha : IsSelfAdjoint a)
    (l : ℝ) :
    (⨆ μ : Set.Iio l, (LinearMap.ker
        (((((μ : ℝ)) • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ).topologicalClosure
      = (LinearMap.ker (((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ := by
  refine le_antisymm ?_ ?_
  · refine Submodule.topologicalClosure_minimal _ (iSup_le fun μ =>
      Submodule.orthogonal_le (ker_posPart_smul_one_sub_antitone a ha μ.2.le))
      (Submodule.isClosed_orthogonal _)
  · have hsub : ((⨆ μ : Set.Iio l, (LinearMap.ker
          (((((μ : ℝ)) • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ).topologicalClosure)ᗮ
        ≤ LinearMap.ker (((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
      intro x hx
      have hker : ∀ μ : Set.Iio l,
          ((((μ : ℝ)) • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) x = 0 := by
        intro μ
        have hle : (LinearMap.ker
              (((((μ : ℝ)) • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ
            ≤ (⨆ ν : Set.Iio l, (LinearMap.ker
              (((((ν : ℝ)) • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H)
                : H →ₗ[ℂ] H))ᗮ).topologicalClosure :=
          (le_iSup (fun ν : Set.Iio l => (LinearMap.ker
            (((((ν : ℝ)) • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ) μ).trans
            (Submodule.le_topologicalClosure _)
        have h1 : x ∈ (LinearMap.ker
            (((((μ : ℝ)) • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮᗮ :=
          Submodule.orthogonal_le hle hx
        rwa [IsClosed.orthogonal_orthogonal
          ((((μ : ℝ) • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H)).isClosed_ker] at h1
      change ((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) x = 0
      rw [← norm_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
      rcases eq_or_ne x 0 with rfl | hx0
      · simpa using hε.le
      have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨μ, hμl, hμ⟩ : ∃ μ, μ < l ∧ l - μ < ε / ‖x‖ := by
        have hpos : 0 < ε / ‖x‖ := by positivity
        exact ⟨l - (ε / ‖x‖) / 2, by linarith, by linarith⟩
      calc ‖((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) x‖
          = ‖(((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H)
              - ((μ • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H)) x‖ := by
            rw [_root_.sub_apply, hker ⟨μ, hμl⟩, sub_zero]
        _ ≤ ‖(((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H)
              - ((μ • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H))‖ * ‖x‖ := le_opNorm _ _
        _ ≤ (l - μ) * ‖x‖ := by
            have := norm_posPart_smul_one_sub_sub_le a ha hμl.le
            exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ ≤ 0 + ε := by
            have h2 : (l - μ) * ‖x‖ < (ε / ‖x‖) * ‖x‖ :=
              mul_lt_mul_of_pos_right hμ hx'
            rw [div_mul_cancel₀ ε (ne_of_gt hx')] at h2
            linarith
    calc (LinearMap.ker (((l • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ
        ≤ (((⨆ μ : Set.Iio l, (LinearMap.ker
            (((((μ : ℝ)) • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H)
              : H →ₗ[ℂ] H))ᗮ).topologicalClosure)ᗮ)ᗮ :=
          Submodule.orthogonal_le hsub
      _ = _ := IsClosed.orthogonal_orthogonal (Submodule.isClosed_topologicalClosure _)

/-- Left-continuity of Sakai's resolution (*C⋆-Algebras and W⋆-Algebras*, 1.11.1 and
1.11.3 (2)): `e(μ) x → e(λ) x` as `μ ↑ λ`, for every vector `x` -- continuity from the left in
the strong operator topology.  The ranges below `λ` fill up the range at `λ`
(`topologicalClosure_iSup_Iio_ker_orthogonal`) and monotone families of orthogonal
projections converge strongly to the projection onto the closure of their supremum
(mathlib's `Submodule.starProjection_tendsto_closure_iSup`). -/
theorem tendsto_sakaiResolution_apply_nhdsWithin_Iio (a : H →L[ℂ] H) (ha : IsSelfAdjoint a)
    (l : ℝ) (x : H) :
    Filter.Tendsto (fun μ => sakaiResolution a μ x) (𝓝[<] l)
      (𝓝 (sakaiResolution a l x)) := by
  rw [← tendsto_comp_coe_Iio_atTop]
  have hmono : Monotone (fun μ : Set.Iio l => (LinearMap.ker
      (((((μ : ℝ)) • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ) :=
    fun μ ν h => Submodule.orthogonal_le (ker_posPart_smul_one_sub_antitone a ha h)
  have key := Submodule.starProjection_tendsto_closure_iSup (𝕜 := ℂ)
    (fun μ : Set.Iio l => (LinearMap.ker
      (((((μ : ℝ)) • (1 : H →L[ℂ] H) - a)⁺ : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ) hmono x
  rw [Submodule.starProjection_inj.mpr (topologicalClosure_iSup_Iio_ker_orthogonal a ha l)]
    at key
  exact key

end Sakai

end ContinuousLinearMap
