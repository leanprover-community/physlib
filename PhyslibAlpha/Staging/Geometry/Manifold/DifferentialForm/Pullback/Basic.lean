module

public import PhyslibAlpha.Staging.Geometry.Manifold.DifferentialForm.Basic
public import PhyslibAlpha.Staging.Geometry.Manifold.MFDeriv.NormedSpace

public section

noncomputable section

namespace TauCeti

open Set Filter
open scoped Manifold Topology

variable {E H M E' H' M' E'' H'' M'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  [TopologicalSpace M''] [ChartedSpace H'' M''] {I'' : ModelWithCorners ℝ E'' H''}
  {k : ℕ}

section Definitions

variable {V : M' → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)]

/-- Pullback using the derivative within `s`; the value bundle is pulled back along `f`. -/

def bundleMpullbackWithin (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') (s : Set M) (ω : RoughBundleForm I' M' V k) :
    RoughBundleForm I M (fun x ↦ V (f x)) k :=
  fun x ↦ (ω (f x)).compContinuousLinearMap (mfderivWithin I I' f s x)

/-- Evaluation of within-set pullback on tangent vectors. -/

@[simp]

theorem bundleMpullbackWithin_apply (f : M → M') (s : Set M)
    (ω : RoughBundleForm I' M' V k) (x : M) (v : Fin k → TangentSpace I x) :
    bundleMpullbackWithin I I' f s ω x v =
      ω (f x) (fun i ↦ mfderivWithin I I' f s x (v i)) := (rfl)

/-- Pullback of a rough form, with values in the pulled-back value bundle. -/

def bundleMpullback (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') (ω : RoughBundleForm I' M' V k) :
    RoughBundleForm I M (fun x ↦ V (f x)) k :=
  fun x ↦ (ω (f x)).compContinuousLinearMap (mfderiv I I' f x)

/-- Evaluation of pullback on tangent vectors. -/

@[simp]

theorem bundleMpullback_apply (f : M → M') (ω : RoughBundleForm I' M' V k)
    (x : M) (v : Fin k → TangentSpace I x) :
    bundleMpullback I I' f ω x v = ω (f x) (fun i ↦ mfderiv I I' f x (v i)) := (rfl)

/-- The within-set construction on the whole manifold is ordinary pullback. -/

@[simp]

theorem bundleMpullbackWithin_univ (f : M → M') (ω : RoughBundleForm I' M' V k) :
    bundleMpullbackWithin I I' f univ ω = bundleMpullback I I' f ω := by
  ext x v
  simp

/-- Within-set pullback preserves the zero form. -/

@[simp]

theorem bundleMpullbackWithin_zero (f : M → M') (s : Set M) :
    bundleMpullbackWithin I I' f s (0 : RoughBundleForm I' M' V k) = 0 := by
  ext x v
  simp

/-- Pullback preserves the zero form. -/

@[simp]

theorem bundleMpullback_zero (f : M → M') :
    bundleMpullback I I' f (0 : RoughBundleForm I' M' V k) = 0 := by
  simpa only [bundleMpullbackWithin_univ] using
    (bundleMpullbackWithin_zero (I := I) (I' := I') (V := V) (k := k) f univ)

/-- Within-set pullback distributes over addition. -/

@[simp]

theorem bundleMpullbackWithin_add [∀ y, ContinuousAdd (V y)] (f : M → M') (s : Set M)
    (ω η : RoughBundleForm I' M' V k) :
    bundleMpullbackWithin I I' f s (ω + η) =
      bundleMpullbackWithin I I' f s ω + bundleMpullbackWithin I I' f s η := by
  ext x v
  simp

/-- Pullback distributes over addition. -/

@[simp]

theorem bundleMpullback_add [∀ y, ContinuousAdd (V y)] (f : M → M')
    (ω η : RoughBundleForm I' M' V k) :
    bundleMpullback I I' f (ω + η) = bundleMpullback I I' f ω + bundleMpullback I I' f η := by
  simpa only [bundleMpullbackWithin_univ] using
    (bundleMpullbackWithin_add (I := I) (I' := I') f univ ω η)

/-- Within-set pullback commutes with scalar multiplication of the values, by any scalars
acting continuously on the fibres and commuting with the real action. -/

@[simp]

theorem bundleMpullbackWithin_smul {S : Type*} [Monoid S] [∀ y, DistribMulAction S (V y)]
    [∀ y, ContinuousConstSMul S (V y)] [∀ y, SMulCommClass ℝ S (V y)]
    (f : M → M') (s : Set M) (c : S) (ω : RoughBundleForm I' M' V k) :
    bundleMpullbackWithin I I' f s (c • ω) = c • bundleMpullbackWithin I I' f s ω := by
  ext x v
  simp

/-- Pullback commutes with scalar multiplication of the values, by any scalars acting
continuously on the fibres and commuting with the real action. -/

@[simp]

theorem bundleMpullback_smul {S : Type*} [Monoid S] [∀ y, DistribMulAction S (V y)]
    [∀ y, ContinuousConstSMul S (V y)] [∀ y, SMulCommClass ℝ S (V y)]
    (f : M → M') (c : S) (ω : RoughBundleForm I' M' V k) :
    bundleMpullback I I' f (c • ω) = c • bundleMpullback I I' f ω := by
  simpa only [bundleMpullbackWithin_univ] using
    (bundleMpullbackWithin_smul (I := I) (I' := I') f univ c ω)

end Definitions

section Identity

variable {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)]

/-- Pullback by the identity fixes a rough form. -/

@[simp]

theorem bundleMpullback_id (ω : RoughBundleForm I M V k) : bundleMpullback I I id ω = ω := by
  ext x v
  simp [mfderiv_id]

end Identity

section Composition

variable {V : M'' → Type*} [∀ z, AddCommGroup (V z)] [∀ z, Module ℝ (V z)]
  [∀ z, TopologicalSpace (V z)]

/-- The chain rule for bundle-valued pullback at one point. -/

theorem bundleMpullback_comp_at {f : M → M'} {g : M' → M''} {x : M}
    (hf : MDifferentiableAt I I' f x) (hg : MDifferentiableAt I' I'' g (f x))
    (ω : RoughBundleForm I'' M'' V k) :
    bundleMpullback I I'' (g ∘ f) ω x =
      bundleMpullback I I' f (bundleMpullback I' I'' g ω) x := by
  ext v
  simp [mfderiv_comp x hg hf]

/-- Pullback reverses composition of differentiable maps. -/

theorem bundleMpullback_comp {f : M → M'} {g : M' → M''}
    (hf : MDifferentiable I I' f) (hg : MDifferentiable I' I'' g)
    (ω : RoughBundleForm I'' M'' V k) :
    bundleMpullback I I'' (g ∘ f) ω =
      bundleMpullback I I' f (bundleMpullback I' I'' g ω) :=
  funext fun x ↦ bundleMpullback_comp_at (hf x) (hg (f x)) ω

end Composition

section FixedCoefficients

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- Pullback of a fixed-coefficient form using the derivative within `s`. -/

def mpullbackWithin (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') (s : Set M) (ω : RoughForm I' M' F k) : RoughForm I M F k :=
  bundleMpullbackWithin I I' f s ω

/-- Evaluation of fixed-coefficient within-set pullback on tangent vectors. -/

@[simp]

theorem mpullbackWithin_apply (f : M → M') (s : Set M) (ω : RoughForm I' M' F k)
    (x : M) (v : Fin k → TangentSpace I x) :
    mpullbackWithin I I' f s ω x v =
      ω (f x) (fun i ↦ mfderivWithin I I' f s x (v i)) :=
  bundleMpullbackWithin_apply f s ω x v

/-- Pullback of a fixed-coefficient rough form along the manifold derivative. -/

def mpullback (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (f : M → M') (ω : RoughForm I' M' F k) : RoughForm I M F k :=
  bundleMpullback I I' f ω

/-- Evaluation of fixed-coefficient pullback on tangent vectors. -/

@[simp]

theorem mpullback_apply (f : M → M') (ω : RoughForm I' M' F k)
    (x : M) (v : Fin k → TangentSpace I x) :
    mpullback I I' f ω x v = ω (f x) (fun i ↦ mfderiv I I' f x (v i)) :=
  bundleMpullback_apply f ω x v

/-- Pullback within the whole manifold is ordinary pullback. -/

@[simp]

theorem mpullbackWithin_univ (f : M → M') (ω : RoughForm I' M' F k) :
    mpullbackWithin I I' f univ ω = mpullback I I' f ω :=
  bundleMpullbackWithin_univ f ω

/-- Pullback preserves zero. -/

@[simp]

theorem mpullback_zero (f : M → M') : mpullback I I' f (0 : RoughForm I' M' F k) = 0 :=
  bundleMpullback_zero f

/-- Pullback preserves addition. -/

@[simp]

theorem mpullback_add [ContinuousAdd F] (f : M → M') (ω η : RoughForm I' M' F k) :
    mpullback I I' f (ω + η) = mpullback I I' f ω + mpullback I I' f η :=
  bundleMpullback_add f ω η

/-- Pullback respects scalar multiplication of the coefficients, by any scalars acting
continuously on the coefficient space and commuting with the real action. -/

@[simp]

theorem mpullback_smul {S : Type*} [Monoid S] [DistribMulAction S F]
    [ContinuousConstSMul S F] [SMulCommClass ℝ S F] (f : M → M') (c : S)
    (ω : RoughForm I' M' F k) : mpullback I I' f (c • ω) = c • mpullback I I' f ω :=
  bundleMpullback_smul f c ω

/-- Pullback by the identity fixes forms. -/

@[simp]

theorem mpullback_id (ω : RoughForm I M F k) : mpullback I I id ω = ω :=
  bundleMpullback_id ω

/-- Pullback reverses composition of differentiable maps. -/

theorem mpullback_comp {f : M → M'} {g : M' → M''}
    (hf : MDifferentiable I I' f) (hg : MDifferentiable I' I'' g)
    (ω : RoughForm I'' M'' F k) :
    mpullback I I'' (g ∘ f) ω = mpullback I I' f (mpullback I' I'' g ω) :=
  bundleMpullback_comp hf hg ω

end FixedCoefficients

section NormedCoefficients

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end NormedCoefficients
end TauCeti
