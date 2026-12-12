/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

@[expose] public section

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Over equal base points, `tangentSpaceCast` is heterogeneously the identity. -/
theorem heq_tangentSpaceCast {x y : M} (hxy : x = y) (w : TangentSpace I x) :
    HEq (tangentSpaceCast I x y w) w := by
  subst hxy
  rfl

end Manifold

/-- The inverse of the canonical identification of a tangent space of a normed space with the
space itself is the identity. -/
theorem NormedSpace.fromTangentSpace_symm_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : E) (v : E) :
    (NormedSpace.fromTangentSpace (𝕜 := 𝕜) x).symm v = v := rfl

/-- The second coordinate of a tangent-bundle chart is the tangent coordinate change from the base
point to the chart centre. -/
@[simp, mfld_simps]
theorem TangentBundle.coe_chartAt_snd {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p q : TangentBundle I M) :
    ((chartAt (ModelProd H E) q) p).2 = tangentCoordChange I p.1 q.1 p.1 p.2 :=
  rfl
