module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import PhyslibAlpha.Staging.Geometry.Symplectic.Cotangent.StrongDual
public import PhyslibAlpha.Staging.LinearAlgebra.BilinearMap.Multilinear

public section

open ContinuousAlternatingMap

noncomputable section

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Liouville form read as a continuous linear map of the base point: `(q, p)` is sent to the
one-form `(δq, δp) ↦ p(δq)`, which depends linearly and continuously on `(q, p)`. This packaging
is what gives the smoothness of `TauCeti.cotangentLiouvilleForm`. -/

noncomputable def cotangentLiouvilleFormCLM :
    (V × StrongDual ℝ V) →L[ℝ]
      ((V × StrongDual ℝ V) [⋀^Fin 1]→L[ℝ] ℝ) :=
  (LinearIsometryEquiv.toContinuousLinearEquiv <|
    ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
      (E := V × StrongDual ℝ V) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap.comp <|
    ((ContinuousLinearMap.compL ℝ (V × StrongDual ℝ V) V ℝ).flip
      (ContinuousLinearMap.fst ℝ V (StrongDual ℝ V))).comp <|
        ContinuousLinearMap.snd ℝ V (StrongDual ℝ V)

/-- The tautological one-form on the linear cotangent space. At `(q, p)`, it evaluates a tangent
vector `(δq, δp)` by `p(δq)`. -/

noncomputable def cotangentLiouvilleForm (x : V × StrongDual ℝ V) :
    (V × StrongDual ℝ V) [⋀^Fin 1]→L[ℝ] ℝ :=
  cotangentLiouvilleFormCLM x

/-- The Liouville form is the underlying function of the continuous linear map
`TauCeti.cotangentLiouvilleFormCLM`. -/

lemma cotangentLiouvilleForm_eq_coe :
    cotangentLiouvilleForm (V := V) = ⇑(cotangentLiouvilleFormCLM (V := V)) := by
  funext y
  rfl

/-- The Liouville form evaluates by pairing the covector at the base point with the horizontal
component of the tangent vector. -/

@[simp]

lemma cotangentLiouvilleForm_apply (x : V × StrongDual ℝ V)
    (v : Fin 1 → V × StrongDual ℝ V) :
    cotangentLiouvilleForm x v = x.2 (v 0).1 := by
  simp [cotangentLiouvilleForm, cotangentLiouvilleFormCLM]

/-- The Liouville one-form is smooth as a form-valued function of its base point, being a
continuous linear function of that point. -/

lemma contDiff_cotangentLiouvilleForm {n : WithTop ℕ∞} :
    ContDiff ℝ n (cotangentLiouvilleForm (V := V)) := by
  rw [cotangentLiouvilleForm_eq_coe]
  exact ContinuousLinearMap.contDiff _

/-- The Liouville one-form is differentiable as a form-valued function of its base point. -/

lemma differentiable_cotangentLiouvilleForm :
    Differentiable ℝ (cotangentLiouvilleForm (V := V)) := by
  rw [cotangentLiouvilleForm_eq_coe]
  exact ContinuousLinearMap.differentiable _

/-- The Liouville one-form is differentiable at every base point. -/

lemma differentiableAt_cotangentLiouvilleForm (x : V × StrongDual ℝ V) :
    DifferentiableAt ℝ (cotangentLiouvilleForm (V := V)) x :=
  differentiable_cotangentLiouvilleForm x

/-- The scalar coefficient obtained by evaluating the Liouville form on a fixed vector has the
expected derivative: only the covector coordinate of the base point varies. -/

private lemma hasFDerivAt_cotangentLiouvilleForm_apply
    (v : Fin 1 → V × StrongDual ℝ V)
    (x : V × StrongDual ℝ V) :
    HasFDerivAt (fun y ↦ cotangentLiouvilleForm y v)
      ((ContinuousLinearMap.apply ℝ ℝ (v 0).1).comp
        (ContinuousLinearMap.snd ℝ V (StrongDual ℝ V))) x := by
  let L := (ContinuousLinearMap.apply ℝ ℝ (v 0).1).comp
    (ContinuousLinearMap.snd ℝ V (StrongDual ℝ V))
  have hfun : (fun y ↦ cotangentLiouvilleForm y v) = L := by
    funext y
    simp [L]
  rw [hfun]
  exact L.hasFDerivAt

/-- Coordinate formula for the exterior derivative of the Liouville form, evaluated on two
tangent vectors: `dλ_x(v, w) = δp_v(δq_w) - δp_w(δq_v)`. -/

@[simp]

lemma extDeriv_cotangentLiouvilleForm_apply (x : V × StrongDual ℝ V)
    (v : Fin 2 → V × StrongDual ℝ V) :
    extDeriv cotangentLiouvilleForm x v =
      (v 0).2 (v 1).1 - (v 1).2 (v 0).1 := by
  rw [extDeriv_apply]
  · rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul,
      Fin.val_one, pow_one, neg_smul, one_smul]
    rw [(hasFDerivAt_cotangentLiouvilleForm_apply (Fin.removeNth 0 v) x).fderiv,
      (hasFDerivAt_cotangentLiouvilleForm_apply (Fin.removeNth 1 v) x).fderiv]
    simp [Fin.removeNth, sub_eq_add_neg]
  · exact differentiableAt_cotangentLiouvilleForm x

/-- The canonical cotangent symplectic form is minus the exterior derivative of the Liouville
form, with the identity stated in the direction of the convention `ω = -dλ`. -/

lemma neg_extDeriv_cotangentLiouvilleForm_apply (x : V × StrongDual ℝ V)
    (v : Fin 2 → V × StrongDual ℝ V) :
    -extDeriv cotangentLiouvilleForm x v =
      strongDualCotangentSymplecticForm (v 0) (v 1) := by
  rw [extDeriv_cotangentLiouvilleForm_apply,
    strongDualCotangentSymplecticForm_apply]
  ring

end TauCeti

namespace ContinuousLinearEquiv

open TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

end ContinuousLinearEquiv

end
