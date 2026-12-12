module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
import PhyslibAlpha.Staging.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

public section

namespace TauCeti

open ContinuousLinearMap Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The momentum transforms as a covector.** Let `φ : E → F` be a map of configuration spaces,
and let `ℓ` and `ℓ'` be Lagrangians on `E` and `F` with `ℓ(q, u) = ℓ'(φ q, Dφ_q u)` for velocities
`u` near `v`, where `u ↦ ℓ'(φ q, u)` is differentiable at `Dφ_q v`. Then the momentum of `ℓ` at
`(q, v)` is the momentum of `ℓ'` at `(φ q, Dφ_q v)` composed with `Dφ_q`. -/

theorem momentum_eq_comp_of_comp {ℓ : E × E → ℝ} {ℓ' : F × F → ℝ} {φ : E → F} {x : E × E}
    (hL : (fun u ↦ ℓ (x.1, u)) =ᶠ[𝓝 x.2] fun u ↦ ℓ' (φ x.1, fderiv ℝ φ x.1 u))
    (hL' : DifferentiableAt ℝ (fun u ↦ ℓ' (φ x.1, u)) (fderiv ℝ φ x.1 x.2)) :
    fderiv ℝ (fun u ↦ ℓ (x.1, u)) x.2 =
      (fderiv ℝ (fun u ↦ ℓ' (φ x.1, u)) (fderiv ℝ φ x.1 x.2)).comp (fderiv ℝ φ x.1) := by
  rw [hL.fderiv_eq]
  exact (hL'.hasFDerivAt.comp x.2 (fderiv ℝ φ x.1).hasFDerivAt).fderiv

/-- **The transformation law of the force.** Let `φ : E → F` be differentiable at `q`, with
`Dφ` differentiable at `q`, and let `ℓ` and `ℓ'` be Lagrangians on `E` and `F` with
`ℓ(y, v) = ℓ'(φ y, Dφ_y v)` for positions `y` near `q`, where `ℓ'` is differentiable at
`(φ q, Dφ_q v)`. Then the force of `ℓ` at `(q, v)` is

`∂_q ℓ(q, v) = ∂_q ℓ'(φ q, Dφ_q v) ∘ Dφ_q + ∂_v ℓ'(φ q, Dφ_q v) ∘ D²φ_q(·, v)`. -/

theorem force_eq_of_comp {ℓ : E × E → ℝ} {ℓ' : F × F → ℝ} {φ : E → F} {x : E × E}
    (hL : (fun y ↦ ℓ (y, x.2)) =ᶠ[𝓝 x.1] fun y ↦ ℓ' (φ y, fderiv ℝ φ y x.2))
    (hL' : DifferentiableAt ℝ ℓ' (φ x.1, fderiv ℝ φ x.1 x.2)) (hφ : DifferentiableAt ℝ φ x.1)
    (hDφ : DifferentiableAt ℝ (fderiv ℝ φ) x.1) :
    fderiv ℝ (fun y ↦ ℓ (y, x.2)) x.1 =
      (fderiv ℝ (fun y ↦ ℓ' (y, fderiv ℝ φ x.1 x.2)) (φ x.1)).comp (fderiv ℝ φ x.1) +
        (fderiv ℝ (fun u ↦ ℓ' (φ x.1, u)) (fderiv ℝ φ x.1 x.2)).comp
          ((fderiv ℝ (fderiv ℝ φ) x.1).flip x.2) := by
  -- The map `y ↦ (φ y, Dφ_y v)` has derivative `a ↦ (Dφ_q a, D²φ_q a v)` at `q`.
  have hT : HasFDerivAt (fun y ↦ (φ y, fderiv ℝ φ y x.2))
      ((fderiv ℝ φ x.1).prod ((fderiv ℝ (fderiv ℝ φ) x.1).flip x.2)) x.1 :=
    hφ.hasFDerivAt.prodMk ((hDφ.hasFDerivAt.clm_apply (hasFDerivAt_const x.2 x.1)).congr_fderiv
      (by simp))
  have hd : HasFDerivAt (fun y ↦ ℓ' (φ y, fderiv ℝ φ y x.2))
      ((fderiv ℝ ℓ' (φ x.1, fderiv ℝ φ x.1 x.2)).comp
        ((fderiv ℝ φ x.1).prod ((fderiv ℝ (fderiv ℝ φ) x.1).flip x.2))) x.1 :=
    hL'.hasFDerivAt.comp x.1 hT
  rw [hL.fderiv_eq, hd.fderiv]
  ext a
  simp [fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hL']

variable {L : ℝ → E × E → ℝ} {L' : ℝ → F × F → ℝ} {φ : E → F} {q v : ℝ → E} {t : ℝ}

/-- **The Euler–Lagrange expression transforms as a covector.** Let `q` have velocity `v t` at `t`,
let `φ : E → F` be `C²` at `q t`, and let the Lagrangians be related by
`L(s, y, u) = L'(s, φ y, Dφ_y u)` near `(q s, v s)` for times `s` near `t`, with `L' s`
differentiable at `(φ (q s), Dφ_{q s} (v s))`. If the momentum `∂_v L'` along the image curve
`(φ ∘ q, Dφ_q v)` has derivative `P` at `t`, then the momentum `∂_v L` along `(q, v)` has
derivative `∂_q L(t, q, v) + (P - ∂_q L'(t, φ q, Dφ_q v)) ∘ Dφ_q` at `t`. -/

theorem hasDerivAt_momentum_of_comp (hq : HasDerivAt q (v t) t) (hφ : ContDiffAt ℝ 2 φ (q t))
    (hL : ∀ᶠ s in 𝓝 t, L s =ᶠ[𝓝 (q s, v s)] fun y ↦ L' s (φ y.1, fderiv ℝ φ y.1 y.2))
    (hL' : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (L' s) (φ (q s), fderiv ℝ φ (q s) (v s)))
    {P : StrongDual ℝ F}
    (hp : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L' s (φ (q s), u)) (fderiv ℝ φ (q s) (v s))) P t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t) +
        (P - fderiv ℝ (fun y ↦ L' t (y, fderiv ℝ φ (q t) (v t))) (φ (q t))).comp
          (fderiv ℝ φ (q t))) t := by
  have hφd : DifferentiableAt ℝ φ (q t) := hφ.differentiableAt (by norm_num)
  have hDφ : DifferentiableAt ℝ (fderiv ℝ φ) (q t) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ φ (q t) := hφ.isSymmSndFDerivAt (by simp)
  -- Near `t`, the momentum of `L` is that of `L'` composed with `Dφ_{q s}`.
  have hmom : (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s)) =ᶠ[𝓝 t] fun s ↦
      (fderiv ℝ (fun u ↦ L' s (φ (q s), u)) (fderiv ℝ φ (q s) (v s))).comp
        (fderiv ℝ φ (q s)) := by
    filter_upwards [hL, hL'] with s hs hs'
    exact momentum_eq_comp_of_comp (ℓ := L s) (ℓ' := L' s) (φ := φ) (x := (q s, v s))
      (hs.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))
      (hs'.comp (fderiv ℝ φ (q s) (v s)) (hasFDerivAt_prodMk_right _ _).differentiableAt)
  have hA : HasDerivAt (fun s ↦ fderiv ℝ φ (q s)) (fderiv ℝ (fderiv ℝ φ) (q t) (v t)) t :=
    hDφ.hasFDerivAt.comp_hasDerivAt t hq
  have hforce := force_eq_of_comp (ℓ := L t) (ℓ' := L' t) (φ := φ) (x := (q t, v t))
    (hL.self_of_nhds.comp_tendsto (tendsto_id.prodMk_nhds tendsto_const_nhds))
    hL'.self_of_nhds hφd hDφ
  refine ((hp.clm_comp hA).congr_of_eventuallyEq hmom).congr_deriv ?_
  rw [hforce]
  ext w
  simp [hsymm (v t) w]
  ring

/-- **Euler–Lagrange equations pull back along changes of coordinates.** Let `q` have velocity
`v t` at `t`, let `φ : E → F` be `C²` at `q t`, and let the Lagrangians be related by
`L(s, y, u) = L'(s, φ y, Dφ_y u)` near `(q s, v s)` for times `s` near `t`, with `L' s`
differentiable at `(φ (q s), Dφ_{q s} (v s))`. If the image curve `φ ∘ q` with velocity field
`Dφ_q v` satisfies the Euler–Lagrange equation of `L'` at `t`, then `q` with velocity field `v`
satisfies the Euler–Lagrange equation of `L` at `t`. No invertibility of `Dφ` is needed. -/

theorem eulerLagrange_of_comp (hq : HasDerivAt q (v t) t) (hφ : ContDiffAt ℝ 2 φ (q t))
    (hL : ∀ᶠ s in 𝓝 t, L s =ᶠ[𝓝 (q s, v s)] fun y ↦ L' s (φ y.1, fderiv ℝ φ y.1 y.2))
    (hL' : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (L' s) (φ (q s), fderiv ℝ φ (q s) (v s)))
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L' s (φ (q s), u)) (fderiv ℝ φ (q s) (v s)))
      (fderiv ℝ (fun y ↦ L' t (y, fderiv ℝ φ (q t) (v t))) (φ (q t))) t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L t (y, v t)) (q t)) t := by
  simpa using hasDerivAt_momentum_of_comp hq hφ hL hL' hEL

end TauCeti
